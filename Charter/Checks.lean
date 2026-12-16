import Charter.RenewalChecks
import Charter.FirstSurface
import Charter.ExampleEvidence
namespace Charter.Fixtures
open Legislation

def managerRows := basis .operating ++ [observation (.hiredManager .operating "A" .retained) true "office register, minute 10"]
def replaced := observationAt 25 (.hiredManager .operating "A" .retained) false "office register, replacement"
#guard ((managerBinds .operating "A" 3).condition.eval (records managerRows) (viewAt 20)) == some true
#guard ((managerBinds .operating "A" 3).condition.eval (records (replaced :: managerRows)) (viewAt 30)) == some false
#guard ((managerBinds .holding "A" 3).condition.eval (records managerRows) (viewAt 20)) == none


def changeRows := basis .operating ++ [
  observation (.approval (.code "a") .signedApproval) true "signed approval for a",
  observation (.publication (.code "b") .publishedAt) 100 "publication for b"]
def publishedA := observation (.publication (.code "a") .publishedAt) 100 "publication for a" :: changeRows
-- Autonomy evidence from the member register.
def membersRows (holding operating : Bool) := [
  observation (.members .holding .entitiesOnly) holding "member register, Holding Company",
  observation (.members .operating .entitiesOnly) operating "member register, Operating Company"]
def autonomousA := membersRows true true ++ publishedA
def foundingA := membersRows false true ++ publishedA
#guard (clearedChange (.code "a")).eval (records changeRows) (viewAt 5000) == none
-- After autonomy the full publication period applies.
#guard (clearedChange (.code "a")).eval (records autonomousA) (viewAt (100 + timelockMinutes - 1)) == some false
#guard (clearedChange (.code "a")).eval (records autonomousA) (viewAt (100 + timelockMinutes)) == some true
-- Before autonomy an individual is still a member, so publication alone suffices.
#guard (clearedChange (.code "a")).eval (records foundingA) (viewAt 100) == some true
#guard (clearedChange (.code "a")).eval (records foundingA) (viewAt 99) == some false
-- Unknown autonomy waits for the full period.
#guard (clearedChange (.code "a")).eval (records publishedA) (viewAt 101) == none
#guard (clearedChange (.code "a")).eval (records publishedA) (viewAt (100 + timelockMinutes)) == some true
#guard (autonomous).eval (records (membersRows true true)) view == some true

-- Article X. A key is an office key only for an attested instance of a measurement in effect.
def keyRows := autonomousA ++ [observation (.attestation "k1" "a" .boundToInstance) true "verifier report"]
#guard (officeKey "k1" "a").condition.eval (records keyRows) (viewAt (100 + timelockMinutes)) == some true
#guard (officeKey "k1" "a").condition.eval (records keyRows) (viewAt 200) == some false
#guard (officeKey "k2" "a").condition.eval (records keyRows) (viewAt (100 + timelockMinutes)) == none
-- A provider migration needs the verifier's finding only after autonomy.
def migrationRows (holding : Bool) := basis .operating ++ membersRows holding true
#guard (approveMigration "m").condition.eval (records (migrationRows false)) view == some true
#guard (approveMigration "m").condition.eval (records (migrationRows true)) view == none
#guard (approveMigration "m").condition.eval (records (observation (.preservation "m" .articlePreserved) true "verifier finding" :: migrationRows true)) view == some true
#guard (approveMigration "m").condition.eval (records (observation (.preservation "m" .articlePreserved) false "verifier finding" :: migrationRows true)) view == some false
#guard (approveMigration "m").condition.eval (records (basis .operating)) view == none
-- Office duties switch on with autonomy.
#guard guardKeys.condition.eval (records (membersRows true true)) view == some true
#guard guardKeys.condition.eval (records (membersRows false true)) view == some false
#guard certifyCalls.condition.eval (records []) view == none
#guard (autonomous).eval (records (membersRows false true)) view == some false

def motion (c : Principal) : Motion c := ⟨17, .appointSuccessor "candidate A"⟩
def decision (c : Principal) := observation (.decision c (motion c) .directorResolved) true "joint resolution 17"
def signature (c : Principal) := observation (.signature c (motion c) .officeSignedRecord) true "joint resolution 17"
def supported (rows : List (Entry Q Unit)) (n : Norm) :=
  (n.apply? (records rows) view).isSome

#guard (management .current .holding ⟨2,.bind⟩).consequence == .exercise .founder .holding ⟨2,.bind⟩
#guard supported [adopted (.agreement .holding .current)] (management .current .holding ⟨2,.bind⟩)
#guard !supported [adopted (.agreement .holding .current)] (management .current .holding (motion _))

def operatingRows := basis .operating ++ [signature .operating, decision .operating]
def holdingRows := basis .holding ++ [signature .holding, decision .holding]
#guard supported operatingRows (management .launch .operating (motion _))
#guard !supported (basis .holding ++ operatingRows) (management .launch .holding (motion _))
#guard supported (holdingRows ++ operatingRows) (management .launch .holding (motion _))
#guard !supported operatingRows (management .launch .operating ⟨18, .appointSuccessor "candidate A"⟩)
#guard !supported operatingRows (management .launch .operating ⟨17, .appointSuccessor "candidate B"⟩)
def service : Motion .operating := ⟨4,.delegate .service⟩
def serviceRows := basis .operating ++ [adopted .agency,
  observation (.decision .operating service .directorResolved) true "service resolution",
  observation (.signature .operating service .officeSignedRecord) true "service resolution"]
#guard !supported serviceRows (necessaryTask .operating .service 4)

def trustRows := [adopted .trust, observation (.incumbency "A" .agentCompanyManager) true "manager register"]
#guard supported trustRows (trustee "A")
#guard !supported trustRows (trustee "B")
#guard !supported trustRows (payAgent "A" 25)
def courtRows := [adopted .haltProtocol, observation (.order 12 "R" .haltAndDeliver) true "order 12",
  observation (.access 12 1 "R" "record A" .recordRequested) true "request 1"]
#guard supported courtRows (privateRecord 12 1 "R" "record A")
#guard !supported courtRows (privateRecord 12 1 "R" "record B")
#guard !supported courtRows (release 12 "R")
def unpaid := records [observation (.sale 4 .orderFailed) true "failed order 4"]
#guard (duty (.refund 4)).condition.eval unpaid view == some true
#guard (duty (.refund 5)).condition.eval unpaid view == none
def outstanding : DutyHistory unpaid view [] [.refund 4] :=
  .incur (.unchanged []) _ (by unfold Established; native_decide)
example : ¬ Established unpaid view (.read (Q.performance (.refund 4) .performed)) := by unfold Established; native_decide
end Charter.Fixtures

namespace Charter.Fixtures
open Legislation
#guard !supported serviceRows (management .launch .operating service)
#guard supported [adopted .agentCompanyAgreement] bindAgent
#guard !supported [adopted .agentCompanyAgreement] (einParty .operating)
#guard supported [adopted (.federalDesignation .operating)] (einParty .operating)
#guard !supported [adopted (.federalDesignation .operating)] (einParty .holding)
#guard (release 12 "R").consequence == .release .keyHolders 12 "R"
-- Overflow counts cash and crypto together.
def holdings (crypto cash : Nat) := records [observation (.cryptoHoldings 8 .usdCents) crypto "office valuation",
  observation (.cashHoldings 8 .usdCents) cash "bank statement"]
#guard (overflowTriggered 8).eval (holdings 20000000 5000000) view == some false
#guard (overflowTriggered 8).eval (holdings 20000000 5000001) view == some true
#guard (overflowTriggered 8).eval (records [observation (.cryptoHoldings 8 .usdCents) 30000000 "office valuation"]) view == none
#guard (overflowCents 8).eval (holdings 20000000 5000001) view == some 1
#guard (overflowCents 8).eval (holdings 1000000 0) view == some 0
#guard (distributableOverflow 8).eval (holdings 20000000 5000001) view == none
#guard supported [observation (.publicAct 9 .operating .decreeEntered) true "decree"] (judicialDecree 9 .operating)
#guard !supported [observation (.publicAct 9 .operating .decreeEntered) true "decree"] (judicialDecree 9 .holding)
#guard !supported [observation (.publicAct 9 .operating .decreeEntered) true "decree"] (cancellation 9 .operating)
#guard scheduledOwner .treasury == none
#guard scheduledOwner (.orderAddress 8) == some (.entity .operating)
#guard issues.all (fun i => i.unresolved.eval (records []) view == none)
end Charter.Fixtures

namespace Charter.Fixtures
open Legislation

-- Altering the connective, payee, force, or payment identity breaks these witnesses.
example (person : String) (amount : Nat) :
    (payAgent person amount).condition = .both (trustee person).condition (conflictAuthority .trust amount) := rfl
example (person : String) (amount : Nat) :
    (payAgent person amount).consequence = .trustPayment person .agentCompany amount := rfl
example (person : String) (amount : Nat) : (payAgent person amount).force = .may := rfl
#guard (payAgent "A" 25).condition.eval (records trustRows) view == none
#guard (managerControl .operating "A").force == .mustNot
#guard (necessaryIntermediary .domain ⟨false, false, false⟩).condition.eval (records []) view == some false
#guard (necessaryIntermediary .signCode ⟨false, false, false⟩).condition.eval (records []) view == some true
#guard (necessaryIntermediary .domain ⟨true, false, true⟩).condition.eval (records []) view == some true
#guard (allocationAmount (overflowAllocation 8).consequence).bind
  (fun amount => amount.eval (holdings 20000000 5000001) view) == some 1

end Charter.Fixtures

namespace Charter.Fixtures

-- Each list item remains a distinct act for the same member, company and motion.
example (c : Principal) (n : Nat) :
    (currentBind c n).consequence = .exercise (currentHolder c) c ⟨n, .bind⟩ ∧
    (currentAmend c n).consequence = .exercise (currentHolder c) c ⟨n, .amendAgreement⟩ ∧
    (currentDissolve c n).consequence = .exercise (currentHolder c) c ⟨n, .dissolve⟩ :=
  ⟨rfl, rfl, rfl⟩

def currentPowers (c : Principal) := [currentBind c 1, currentAmend c 2, currentDissolve c 3]
#guard (currentPowers .operating).all (fun rule =>
  rule.force == .empowered && supported [adopted (.agreement .operating .current)] rule &&
    !supported [adopted (.agreement .holding .current)] rule)
#guard !supported [adopted (.agreement .operating .current)] (currentTransfer 4)
#guard supported [adopted (.agreement .holding .current)] (currentTransfer 4)

example (a : Actor) (h : currentMemberOf .operating a) : a = .holding :=
  (soleOperatingMember a).mp h
example : currentMemberOf .holding .founder := (soleHoldingMember .founder).mpr rfl
end Charter.Fixtures

namespace Charter
open Legislation
example (c : Principal) (m : Motion c) :
    (decisionWriting c m).condition = .both (recordedDecision c m) (signatureRecognition c) := rfl
example (c : Principal) (m : Motion c) :
    (decisionWriting c m).consequence = .memberWriting c m := rfl
end Charter
