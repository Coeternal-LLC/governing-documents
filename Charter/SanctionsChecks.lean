import Charter.Sanctions
import Charter.ExampleEvidence
namespace Charter.Sanctions.Checks
open Legislation Charter Charter.Fixtures Charter.Sanctions

/- A listed buyer pays for print order 7 and the order then fails. The office
holds the funds and has not routed any refund. A court later orders the assets
delivered to receiver R. -/
def heldOrder : List (Entry Q Unit) := [
  observation (.orderFunds .operating 7 .fromListedPerson) true "office screening, order 7",
  observation (.orderFunds .operating 7 .held) true "office hold, order 7",
  observation (.orderFunds .operating 7 .refundToPayer) false "no refund routed, order 7",
  observation (.sale 7 .printPaid) true "merchant record, order 7",
  observation (.sale 7 .certificatePaid) true "merchant record, order 7",
  observation (.sale 7 .orderFailed) true "merchant record, order 7",
  adopted .haltProtocol,
  observation (.order 1 "R" .haltAndDeliver) true "court order 1",
  observation (.license 7 .authorizesRelease) false "no OFAC license on file"]

def established (n : Norm) (rows : List (Entry Q Unit)) (v : View Unit := view) : Option Bool :=
  n.condition.eval (records rows) v

def opposed : Force → Force → Bool
  | .must, .mustNot | .mustNot, .must | .may, .mustNot | .mustNot, .may
  | .empowered, .mustNot | .mustNot, .empowered => true
  | _, _ => false

/-- Charter rules for order 7 that the policy could touch. -/
def charterRules : List Norm :=
  [printDuty 7, certificateDuty 7, refundDuty 7, deletionDuty 7, halt 1 "R", stopOperations 1 "R"]

/-- Policy rules for the Operating Company and order 7, for each kind of order. -/
def policyRules : List Norm :=
  rules .operating 7 (.print 7) ++ [noFulfillment .operating 7 (.certificate 7)]

/-- Every pair that names the same act with opposite force and applies on the
records. Found from the acts alone; no pair is listed by hand. -/
def clashes (rows : List (Entry Q Unit)) : List (String × String) :=
  charterRules.flatMap fun c => policyRules.filterMap fun p =>
    if c.consequence == p.consequence && opposed c.force p.force &&
       established c rows == some true && established p rows == some true
    then some (c.citation, p.citation) else none

#eval clashes heldOrder
#guard clashes heldOrder == [("7.1", "4.1"), ("7.1", "4.1"), ("7.1", "4.1"), ("7.1", "6.1")]

/-- A clash as a docket of two stances, decided with and without clause 11.1. -/
def docket (c p : Norm) (rows : List (Entry Q Unit)) (withPolicy : Bool) :=
  resolve (records rows) view
    [⟨charterClause c.citation, .allow, .defeasible, c.condition⟩,
     ⟨policyClause p.citation, .forbid, .defeasible, p.condition⟩]
    (if withPolicy then policyOrder [p.citation] [c.citation] else [])

#guard docket (printDuty 7) (noFulfillment .operating 7 (.print 7)) heldOrder false == .conflict
#guard docket (printDuty 7) (noFulfillment .operating 7 (.print 7)) heldOrder true == .determined .forbid
#guard docket (certificateDuty 7) (noFulfillment .operating 7 (.certificate 7)) heldOrder true == .determined .forbid
#guard docket (refundDuty 7) (noRefund .operating 7) heldOrder true == .determined .forbid
#guard docket (refundDuty 7) (refundToPayer .operating 7) heldOrder true == .determined .forbid
-- Funds that are not held leave the charter duty in force.
#guard docket (printDuty 8) (noFulfillment .operating 8 (.print 8))
  [observation (.sale 8 .printPaid) true "order 8", observation (.orderFunds .holding 8 .held) false "order 8",
   observation (.orderFunds .operating 8 .held) false "order 8", observation (.orderFunds .agentCompany 8 .held) false "order 8"] true == .determined .allow

-- One entity's screening and location of a customer count for every entity.
def screenedSale := [observation (.screening 7 .customerScreened) true "screening, sale 7",
  observation (.screening 7 .customerLocated) true "location, sale 7"]
#guard [Entity.holding, .operating, .agentCompany].all fun e =>
  established (screenCustomer e 7) screenedSale == some false && established (unlocatedCustomer e 7) screenedSale == some false
-- Clause 3.2 follows the policy's list of blocked places. Each blocked place alone stops the sale.
def ruledOut (places : List Place) : List (Entry Q Unit) :=
  places.map fun p => observation (.customerPlace 7 p .customerThere) false "location, sale 7"
#guard (Place.all.filter blocked).all fun p =>
  established (blockedCustomer .operating 7) [observation (.customerPlace 7 p .customerThere) true "location, sale 7"] == some true
-- The sale is clear only when every blocked place is ruled out. One unchecked place leaves it unresolved.
#guard established (blockedCustomer .operating 7) (ruledOut (Place.all.filter blocked)) == some false
#guard (Place.all.filter blocked).all fun p =>
  established (blockedCustomer .operating 7) (ruledOut ((Place.all.filter blocked).erase p)) == none
-- A customer elsewhere is not enough by itself: the blocked places still have to be ruled out.
#guard established (blockedCustomer .operating 7) [observation (.customerPlace 7 .elsewhere .customerThere) true "x"] == none

-- A hold by one entity stops every entity from fulfilling or refunding the order.
#guard [Entity.holding, .operating, .agentCompany].all fun e =>
  established (noRefund e 7) heldOrder == some true && established (noFulfillment e 7 (.print 7)) heldOrder == some true
-- A record that one entity does not hold the funds leaves the question open.
#guard established (noRefund .operating 8) [observation (.orderFunds .operating 8 .held) false "order 8"] == none
-- The duty to hold, and refund routing, bind the entity whose records show them.
#guard established (holdFunds .operating 7) heldOrder == some true
#guard established (holdFunds .agentCompany 7) heldOrder == none
#guard established (refundToPayer .agentCompany 7) heldOrder == none

-- Clause 6.1 delivers all assets as one act, so it never meets the policy's
-- release of one order's funds. See the drafting notes.
#guard !(clashes heldOrder).any (·.1 == "6.1")

-- Definitions rank the other way: the policy may not define a charter term.
#guard definedTerms.all (fun t => !charterTerms.contains t)

-- Fail closed: a copy refreshed at minute 0 is usable through 72 hours.
def listRows := [observationAt 0 (.listCopy .operating .refreshedAt) 0 "list refresh",
  observationAt 0 (.screeningSystem .operating .failed) false "screening health"]
#guard established (stopSales .operating 7) listRows (viewAt timelockMinutes) == some false
#guard established (stopSales .operating 7) listRows (viewAt (timelockMinutes + 1)) == some true

-- With no Article IV record the prohibition is unresolved, not established.
-- The office must treat an unresolved prohibition as binding.
#guard established (screeningChange .operating "s1") [] == none

-- A record made at minute 0 is protected for ten years.
def recordRows := [observationAt 0 (.recordTime 3 .recordedAt) 0 "screening record 3"]
#guard established (keepRecords .operating 3) recordRows (viewAt tenYearsMinutes) == some false
#guard established (keepRecords .operating 3) recordRows (viewAt (tenYearsMinutes - 1)) == some true

end Charter.Sanctions.Checks
