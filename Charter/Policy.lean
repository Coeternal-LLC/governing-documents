import Charter

/-! The AML and sanctions compliance policy in Proviso. Where a sentence of the 10 December
draft does not compile as written, the draft's sentence stays and the text compiled in its
place follows `read as`. -/
namespace Charter.Policy
open Legislation Legislation.Proviso

instance : Coe Entity Actor := ⟨fun | .holding => .holding | .operating => .operating | .agentCompany => .agentCompany⟩

inductive SanctionsList | sdn | consolidated deriving Repr, DecidableEq
def ofacLists : List SanctionsList := [.sdn, .consolidated]

/- Russia and Belarus are not under a full OFAC embargo. They are blocked here because shipping
goods there can need a Commerce Department export license, and the United States bars certain IT
and cloud services to Russia. -/
inductive Place | cuba | iran | northKorea | crimea | donetsk | luhansk | russia | belarus | elsewhere
  deriving Repr, DecidableEq
def blocked : Place → Bool
  | .elsewhere => false
  | _ => true

/-- An order, as the charter's clause 7.1 fulfils it: a certificate or a print order. -/
inductive Order | certificate (number : Nat) | print (number : Nat) deriving Repr, DecidableEq
def Order.number : Order → Nat
  | .certificate n | .print n => n
def Order.duty : Order → Obligation
  | .certificate n => .certificate n
  | .print n => .print n

/-- Ten years in minutes, counting 3,653 days so that leap days never shorten it. -/
def tenYearsMinutes : Nat := 3653 * 24 * 60

party "OFAC" := Issuer.ofac
party "the Office of Foreign Assets Control of the United States Department of the Treasury" := Issuer.ofac
party "the Administrative Agent" := Actor.agentCompany, Entity.agentCompany

category "entity" := Entity
category "sale" := Nat
category "payment" := Nat
category "order" := Order
category "year" := Nat
category "change" := Change
category "sanctions record" := Nat

/-! # AML and sanctions compliance policy
Draft for adoption · 10 December 2026

This policy binds each of the three entities named in the governance charter: the Holding Company, the Operating Company and the Administrative Agent. The charter's designation schedule identifies them. Each entity adopts this policy by a signed entry in the company record, as the adoption section describes. Under charter clause 11.1 the rules of this policy prevail over the rules of the charter, and the definitions of the charter prevail over the definitions of this policy.
-/

article I "Definitions"

  clause 1.1 "Terms"
    party "one of OFAC's lists" := true
    party "the SDN List" := decide (SanctionsList.sdn ∈ ofacLists)
    party "the Consolidated Sanctions List" := decide (SanctionsList.consolidated ∈ ofacLists)
    party "a blocked place" := true
    party "Cuba" := blocked .cuba
    party "Iran" := blocked .iran
    party "North Korea" := blocked .northKorea
    party "the Crimea region of Ukraine" := blocked .crimea
    party "the so-called Donetsk People's Republic region of Ukraine" := blocked .donetsk
    party "the so-called Luhansk People's Republic region of Ukraine" := blocked .luhansk
    party "Russia" := blocked .russia
    party "Belarus" := blocked .belarus
    status "_'s customer is a listed person"
    status "_'s payee is a listed person"
    condition "_'s customer appears on OFAC's lists" := fun (sale : Nat) => Term.read (Q.screening sale .customerListed)
    condition "_'s payee appears on OFAC's lists" := fun (payment : Nat) => Term.read (Q.screening payment .payeeListed)
    status "screening is unavailable for _"
    condition "_'s screening system has failed" := fun (e : Entity) => Term.read (Q.screeningSystem e .failed)
    condition "_'s copy of OFAC's lists is more than _ hours old" := fun (e : Entity) (hours : Nat) =>
      Term.atLeast .clock (.plus (.read (Q.listCopy e .refreshedAt)) (.literal (hours * 60 + 1)))
    quantity "ten years" := (Term.literal tenYearsMinutes : Term Q (.quantity .minutes))

    "“OFAC” means the Office of Foreign Assets Control of the United States Department of the Treasury."
      read as "OFAC is the Office of Foreign Assets Control of the United States Department of the Treasury."
    "OFAC's lists comprise the SDN List and the Consolidated Sanctions List."
      read as "Each of the following is one of OFAC's lists:",
        "(a) the SDN List; and",
        "(b) the Consolidated Sanctions List."
    "“Listed person” means a party that appears on OFAC's lists."
      read as "A sale's customer is a listed person when that sale's customer appears on OFAC's lists.",
        "A payment's payee is a listed person when that payment's payee appears on OFAC's lists."
    "Blocked places comprise Cuba, Iran, North Korea, the Crimea region of Ukraine, the so-called Donetsk People's Republic region of Ukraine, the so-called Luhansk People's Republic region of Ukraine, Russia and Belarus."
      read as "Each of the following is a blocked place:",
        "(a) Cuba;",
        "(b) Iran;",
        "(c) North Korea;",
        "(d) the Crimea region of Ukraine;",
        "(e) the so-called Donetsk People's Republic region of Ukraine;",
        "(f) the so-called Luhansk People's Republic region of Ukraine;",
        "(g) Russia; and",
        "(h) Belarus."
    "“Screening is unavailable” means the screening system has failed or the copy of OFAC's lists is more than seventy-two hours old."
      read as "Screening is unavailable for an entity when that entity's screening system has failed or that entity's copy of OFAC's lists is more than 72 hours old."
    "“Retention period” means ten years from the record."
      read as "“Retention period” means ten years."

  clause 1.2 "Governing text"
    status "the English text of this policy is superior to its Proviso reading" := Effect.superiorText "compliance policy"

    "The English text of this policy is superior to its Proviso reading."

end I

article II "Screening"

  clause 2.1 "Screening before dealing"
    act "complete _" := fun (who : Actor) (sale : Nat) => Effect.sanctions who (.completeSale sale)
    act "make _" := fun (who : Actor) (payment : Nat) => Effect.sanctions who (.makePayment payment)
    /- One entity's screening counts for all three, so the evidence names the transaction and not who screened it. -/
    condition "_'s customer has been screened" := fun (sale : Nat) => Term.read (Q.screening sale .customerScreened)
    condition "_'s payee has been screened" := fun (payment : Nat) => Term.read (Q.screening payment .payeeScreened)

    "An entity must not complete a sale when that sale's customer has not been screened."
    "An entity must not make a payment when that payment's payee has not been screened."

  clause 2.2 "Unavailable screening"
    "An entity must not complete a sale when screening is unavailable."
      read as "An entity must not complete a sale when screening is unavailable for that entity."
    "An entity must not make a payment when screening is unavailable."
      read as "An entity must not make a payment when screening is unavailable for that entity."

  clause 2.3 "Updates"
    act "update its copy of OFAC's lists every day" := fun (who : Actor) => Effect.sanctions who .updateLists

    "Each entity must update its copy of OFAC's lists every day."

end II

article III "Prohibited dealings"

  clause 3.1 "Listed persons"
    "An entity must not complete a sale when the customer is a listed person."
      read as "An entity must not complete a sale when that sale's customer is a listed person."
    "An entity must not make a payment when the payee is a listed person."
      read as "An entity must not make a payment when that payment's payee is a listed person."

  clause 3.2 "Location"
    condition "_'s customer is in a blocked place" := fun (sale : Nat) => Term.read (Q.screening sale .customerInBlockedPlace)
    condition "_'s customer has been located" := fun (sale : Nat) => Term.read (Q.screening sale .customerLocated)

    "An entity must not complete a sale when the customer is in a blocked place."
      read as "An entity must not complete a sale when that sale's customer is in a blocked place."
    "An entity must not complete a sale when that sale's customer has not been located."

end III

article IV "Held funds"

  clause 4.1 "Holding"
    condition "_ receives funds for _ from a listed person" := fun (e : Entity) (order : Order) => Term.read (Q.orderFunds e order.number .fromListedPerson)
    condition "_ holds the funds for _" := fun (e : Entity) (order : Order) => Term.read (Q.orderFunds e order.number .held)
    condition "the funds for _ are held by one of the three entities" := fun (order : Order) => heldByAnEntity order.number
    act "hold the funds for _" := fun (who : Actor) (order : Order) => Effect.sanctions who (.holdFunds order.number)
    act "fulfill _" := fun (who : Entity) (order : Order) => Effect.perform who order.duty
    act "refund _" := fun (who : Entity) (order : Order) => Effect.perform who (.refund order.number)

    "If an entity receives funds from a listed person, the entity must hold those funds."
      read as "If an entity receives funds for an order from a listed person, that entity must hold the funds for that order."
    "An entity must not fulfill an order when the funds for that order are held by one of the three entities."
    "An entity must not refund an order when the funds for that order are held by one of the three entities."

  clause 4.2 "Release"
    act "release the funds for _" := fun (who : Actor) (order : Order) => Effect.sanctions who (.release order.number)
    condition "OFAC has authorized the release of the funds for _" := fun (order : Order) => Term.read (Q.license order.number .authorizesRelease)

    "An entity must not release the funds unless OFAC has authorized the release."
      read as "An entity must not release the funds for an order unless OFAC has authorized the release of the funds for that order."

  clause 4.3 "Reports"
    act "report the funds for _ to OFAC within ten business days" := fun (who : Actor) (order : Order) => Effect.sanctions who (.reportHeld order.number)
    act "file the annual report of held funds for _ by 30 September" := fun (who : Actor) (year : Nat) => Effect.sanctions who (.annualReport year)
    condition "funds were held at the midyear of _" := fun (year : Nat) => Term.read (Q.sanctionsCalendar year .heldAtMidyear)

    "If the entity holds the funds for the order, the Administrative Agent must report the funds to OFAC within ten business days."
      read as "If an entity holds the funds for an order, the Administrative Agent must report the funds for that order to OFAC within ten business days."
    "If an entity held funds at midyear, the Administrative Agent must file the annual report of held funds by 30 September."
      read as "If funds were held at the midyear of a year, the Administrative Agent must file the annual report of held funds for that year by 30 September."

end IV

article V "Changes to screening"

  clause 5.1 "Approval"
    act "make _ to its screening rules" := fun (who : Actor) (change : Change) => Effect.sanctions who (.changeScreening change)
    /- A change takes effect only under charter Article IV, so the lists, the blocked places and
    the staleness limit change on the same public, timelocked path as any office code. -/
    condition "_ has taken effect" := fun (change : Change) => (Charter.Clauses.«Effect of a change».s1 change).condition

    "An entity must not change its screening rules unless the change has taken effect."
      read as "An entity must not make a change to its screening rules unless that change has taken effect."

end V

article VI "Refunds"

  clause 6.1 "Refunds to the payer"
    condition "_ has routed the refund of _ to the payer" := fun (e : Entity) (order : Order) => Term.read (Q.orderFunds e order.number .refundToPayer)

    "An entity must not refund the order when it has not routed the refund to the payer."
      read as "An entity must not refund an order when that entity has not routed the refund of that order to the payer."

end VI

article VII "Records and review"

  clause 7.1 "Retention"
    act "delete _" := fun (who : Actor) (record : Nat) => Effect.sanctions who (.deleteRecord record)
    quantity "the age of _" := fun (record : Nat) =>
      (Term.minus .clock (.read (Q.recordTime record .recordedAt)) : Term Q (.quantity .minutes))

    "An entity must not delete a sanctions record unless the retention period has ended."
      read as "An entity must not delete a sanctions record unless it is false that the retention period exceeds the age of that sanctions record."

  clause 7.2 "Review"
    act "review this policy for _" := fun (who : Actor) (year : Nat) => Effect.sanctions who (.review year)
    condition "the review for _ falls due" := fun (year : Nat) => Term.read (Q.sanctionsCalendar year .reviewDue)

    "The Administrative Agent must review this policy when the review falls due."
      read as "The Administrative Agent must review this policy for each year when the review for that year falls due."

end VII

/-! ## Adoption
Each entity adopts this policy by a signed entry in the company record. The entry names the entity, the capacity in which its signatory acts, the commit of this source, and the SHA-256 of this file and of each file it depends on: `Charter.lean`, `Charter/Terms.lean` and `lake-manifest.json`, which pins the version of Proviso. Copies rendered from this source, including any PDF, bind no one by themselves.
-/

end Charter.Policy
