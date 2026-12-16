import Charter.Docket
import Law.Core.Governance
import Law.Modules.LegalEnglish

-- The charter as first encoded, in the first Proviso surface (phrasebooks and legal_* forms).
-- The charter itself is now Charter.lean. This file is kept because the compliance policy
-- (Charter/Sanctions.lean), the signing checks and the `charter` executable still build on it,
-- and because Charter/ProvisoChecks.lean compares the two encodings.
namespace Charter
open Legislation


/-!
# Governance charter
Working draft · 8 December 2026

This charter governs the Holding Company and the Operating Company. The Administrative Agent is a separate entity. The [designation schedule](https://github.com/Coeternal-LLC/coeternal-charter/blob/main/docs/Designation%20schedule.md) identifies the three entities and the Founding Member. Together, the two companies and the Administrative Agent are the three entities referred to in this charter. The current edition governs until the handover described in clause 1.2. The launch edition then takes effect.
-/

/-!
## I. Membership
-/

/-!
### 1.1 Current members

The sole member of the Holding Company is the Founding Member. The sole member of the Operating Company is the Holding Company.

Once a company's current operating agreement has been executed, its sole member has the following powers.

1. To bind the company.
2. To amend the operating agreement.
3. To dissolve the company.

Once the Holding Company's current operating agreement has been executed, the Founding Member has the power to transfer the interest in the Holding Company.
-/

def currentHolder : Principal → Actor | .holding => .founder | .operating => .holding

def currentMemberOf (company candidate : Actor) : Prop :=
  match company with
  | .holding => candidate = currentHolder .holding
  | .operating => candidate = currentHolder .operating
  | _ => False

phrasebook MembershipTerms where
  | "member of" => currentMemberOf
  | "the Holding Company" => Actor.holding
  | "the Operating Company" => Actor.operating
  | "the Founding Member" => Actor.founder

theorem soleHoldingMember :
  legal_fact "The sole member of the Holding Company is the Founding Member." using MembershipTerms() :=
    fun _ => Iff.rfl

theorem soleOperatingMember :
  legal_fact "The sole member of the Operating Company is the Holding Company." using MembershipTerms() :=
    fun _ => Iff.rfl

theorem holdingMember : currentHolder .holding = Actor.founder := rfl
theorem operatingMember : currentHolder .operating = Actor.holding := rfl

phrasebook CurrentPowerTerms (c : Principal) (serial : Nat) where
  | "a company's current operating agreement has been executed" => executed (.agreement c .current)
  | "its sole member" => currentHolder c
  | "bind the company" => fun (actor : Actor) => Effect.exercise actor c ⟨serial, .bind⟩
  | "amend the operating agreement" => fun (actor : Actor) => Effect.exercise actor c ⟨serial, .amendAgreement⟩
  | "dissolve the company" => fun (actor : Actor) => Effect.exercise actor c ⟨serial, .dissolve⟩

legal_powers "1.1" "Once a company's current operating agreement has been executed, its sole member has the following powers."
    (c : Principal) (serial : Nat) : Norm using CurrentPowerTerms(c, serial) where
  | currentBind => "To bind the company."
  | currentAmend => "To amend the operating agreement."
  | currentDissolve => "To dissolve the company."

phrasebook CurrentTransferTerms (serial : Nat) where
  | "the Founding Member" => MembershipTerms.«the Founding Member»
  | "transfer the interest in the Holding Company" => fun (actor : Actor) => Effect.exercise actor .holding ⟨serial, .transferInterest rfl⟩
  | "the Holding Company's current operating agreement has been executed" => executed (.agreement .holding .current)

def currentTransfer (serial : Nat) : Norm :=
  legal_rule "1.1" "Once the Holding Company's current operating agreement has been executed, the Founding Member has the power to transfer the interest in the Holding Company." using CurrentTransferTerms(serial)

/-!
### 1.2 Handover

Once the company has executed its launch agreement and the signed transfer has been delivered, the member must follow this charter's procedure.
-/

phrasebook LaunchAgreementTerms (c : Principal) where
  | "the company has executed its launch agreement" => (executed (.agreement c .launch) : Cond)
  | "the signed transfer has been delivered" => (Term.read (Q.handover .signedTransferDelivered) : Cond)

def launchAgreement (c : Principal) : Cond :=
  legal_condition "the company has executed its launch agreement and the signed transfer has been delivered" using LaunchAgreementTerms(c)

phrasebook HandoverProcedureTerms (c : Principal) where
  | "the member" => Actor.memberProcedure
  | "follow this charter's procedure" => fun (actor : Actor) => (.useProcedure actor c : Effect)
  | "the company has executed its launch agreement" => (executed (.agreement c .launch) : Cond)
  | "the signed transfer has been delivered" => (Term.read (Q.handover .signedTransferDelivered) : Cond)

def handoverProcedure (c : Principal) : Norm :=
  legal_rule "1.2" "Once the company has executed its launch agreement and the signed transfer has been delivered, the member must follow this charter's procedure." using HandoverProcedureTerms(c)

/-!
### 1.3 Joint resolutions

The office may record a joint resolution on behalf of a company if the resolution identifies that company's part in the motion.
-/

phrasebook JointDecisionTerms (c : Principal) (m : Motion c) where
  | "The office" => Actor.office
  | "record a joint resolution on behalf of a company" => fun (actor : Actor) => (.recordPart actor c m : Effect)
  | "the resolution identifies that company's part in the motion" => (Term.read (Q.decision c m .directorResolved) : Cond)

def jointDecision (c : Principal) (m : Motion c) : Norm :=
  legal_rule "1.3" "The office may record a joint resolution on behalf of a company if the resolution identifies that company's part in the motion." using JointDecisionTerms(c, m)

/-!
### 1.4 Autonomy

Each company is autonomous when every member of the Holding Company is an entity and every member of the Operating Company is an entity.
-/

phrasebook AutonomyTerms (company : Principal) where
  | "Each company" => company
  | "autonomous" => Effect.autonomous
  | "every member of the Holding Company is an entity" => (Term.read (Q.members .holding .entitiesOnly) : Cond)
  | "every member of the Operating Company is an entity" => (Term.read (Q.members .operating .entitiesOnly) : Cond)

def autonomyStatus (company : Principal) : Norm :=
  legal_status "1.4" "Each company is autonomous when every member of the Holding Company is an entity and every member of the Operating Company is an entity." using AutonomyTerms(company)

/- Both companies share one autonomy condition. -/
def autonomous : Cond := (autonomyStatus .holding).condition

/-!
## II. Management
-/

/-!
### 2.1 Reserved business

Reserved matters comprise retaining the manager, replacing the manager, appointing a successor, amending the operating agreement, dissolving the company and delegating a task under Article III. The member must obtain the Director's decision on the motion when the launch agreement is in effect and the motion concerns a reserved matter.
-/

inductive Matter where
  | retention | replacement | succession | amendment | dissolution | delegation | ordinary | transfer
  deriving DecidableEq

def matter {c : Principal} : Business c → Matter
  | .retainManager _ => .retention
  | .replaceManager _ => .replacement
  | .appointSuccessor _ => .succession
  | .amendAgreement => .amendment
  | .dissolve => .dissolution
  | .delegate _ => .delegation
  | .bind => .ordinary
  | .transferInterest _ => .transfer

def reservedMatter : Matter → Bool
  | .ordinary | .transfer => false
  | _ => true

def reserved {c : Principal} (b : Business c) := reservedMatter (matter b)

phrasebook DirectorMattersTerms where
  | "Reserved matters" => fun m => reservedMatter m = true
  | "retaining the manager" => Matter.retention
  | "replacing the manager" => Matter.replacement
  | "appointing a successor" => Matter.succession
  | "amending the operating agreement" => Matter.amendment
  | "dissolving the company" => Matter.dissolution
  | "delegating a task under Article III" => Matter.delegation

theorem directorMatters :
  legal_fact "Reserved matters comprise retaining the manager, replacing the manager, appointing a successor, amending the operating agreement, dissolving the company and delegating a task under Article III." using DirectorMattersTerms() := by
    intro m
    cases m <;> unfold DirectorMattersTerms.«Reserved matters» <;> decide

phrasebook DirectorProcedureTerms (c : Principal) (m : Motion c) where
  | "The member" => Actor.memberProcedure
  | "obtain the Director's decision on the motion" => fun (actor : Actor) => (.obtainDecision actor c m : Effect)
  | "the launch agreement is in effect" => (launchAgreement c : Cond)
  | "the motion concerns a reserved matter" => (Term.literal (reserved m.business) : Cond)

def directorProcedure (c : Principal) (m : Motion c) : Norm :=
  legal_rule "2.1" "The member must obtain the Director's decision on the motion when the launch agreement is in effect and the motion concerns a reserved matter." using DirectorProcedureTerms(c, m)

/-!
### 2.2 Decisions and signatures

Once the company has executed its recognition instrument, a Director decision on that company's motion counts as the member's written act if the office signs the decision record.
-/

phrasebook RecordedDecisionTerms (c : Principal) (m : Motion c) where
  | "the Director has resolved the motion for the company" => (Term.read (Q.decision c m .directorResolved) : Cond)
  | "the office has signed the record for that motion" => (Term.read (Q.signature c m .officeSignedRecord) : Cond)

def recordedDecision (c : Principal) (m : Motion c) : Cond :=
  legal_condition "the Director has resolved the motion for the company and the office has signed the record for that motion" using RecordedDecisionTerms(c, m)

def signatureRecognition (c : Principal) : Cond := executed (.recognition c)

phrasebook DecisionWritingTerms (c : Principal) (m : Motion c) where
  | "a Director decision on that company's motion" =>
      (⟨m, .read (Q.decision c m .directorResolved)⟩ : LegalEnglish.Evidenced Q (Motion c))
  | "the office signs the decision record" => (Term.read (Q.signature c m .officeSignedRecord) : Cond)
  | "the member's written act" => fun (motion : Motion c) => Effect.memberWriting c motion
  | "the company has executed its recognition instrument" => signatureRecognition c

def decisionWriting (c : Principal) (m : Motion c) : Norm :=
  legal_recognition "2.2" "Once the company has executed its recognition instrument, a Director decision on that company's motion counts as the member's written act if the office signs the decision record." using DecisionWritingTerms(c, m)


def management (e : Edition) (c : Principal) (m : Motion c) : Norm := Id.run do
  if e == .current then
    match m.business with
    | .bind => return currentBind c m.serial
    | .amendAgreement => return currentAmend c m.serial
    | .dissolve => return currentDissolve c m.serial
    | .transferInterest h =>
      match c, h with
      | .holding, rfl => return currentTransfer m.serial
    | _ => pure ()
  let officeMatter := match m.business with
    | .appointSuccessor _ | .retainManager _ | .replaceManager _ => true
    | _ => false
  let who := if e == .current then currentHolder c else if officeMatter then .director else .memberProcedure
  let basis := executed (.agreement c e)
  let condition : Cond := match e, m.business with
    | .current, .delegate _ => .gap "III" "No current Administrative Agent agency grant"
    | .current, .appointSuccessor _ => .gap "II" "Current appointment authority"
    | .current, .retainManager _ | .current, .replaceManager _ => .gap "II" "Current Director review exists only in code"
    | .current, _ => basis
    | .launch, .delegate _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND
      signatureRecognition c AND agencySource c AND Issue.necessity.unresolved
    | .launch, _ => launchAgreement c AND executed .directorCharter AND recordedDecision c m AND signatureRecognition c
  return provision "I-II" when condition yields .empowered forAct (.exercise who c m)
where
  agencySource : Principal → Cond
    | .operating => executed .agency
    | .holding => executed (.jointAgency .holding)

/-!
### 2.3 Ordinary business

The manager has power to bind the company in the ordinary course if the launch agreement is in effect, the Director charter has been executed, and the office lists the manager as retained.
-/

phrasebook ManagerBindsTerms (c : Principal) (manager : String) (serial : Nat) where
  | "The manager" => Actor.manager manager
  | "bind the company in the ordinary course" => fun (actor : Actor) => (.exercise actor c ⟨serial, .bind⟩ : Effect)
  | "the launch agreement is in effect" => (launchAgreement c : Cond)
  | "the Director charter has been executed" => (executed .directorCharter : Cond)
  | "the office lists the manager as retained" => (Term.read (Q.hiredManager c manager .retained) : Cond)

def managerBinds (c : Principal) (manager : String) (serial : Nat) : Norm :=
  legal_rule "2.3" "The manager has power to bind the company in the ordinary course if the launch agreement is in effect, the Director charter has been executed, and the office lists the manager as retained." using ManagerBindsTerms(c, manager, serial)

/-!
### 2.4 Replacement

Once the office records the replacement, the outgoing manager must not take on further work for the company. If the office records the replacement and the successor has not been configured, the office must not give the successor new work.
-/

phrasebook ReplacementTerms (c : Principal) (manager : String) where
  | "the outgoing manager" => Actor.manager manager
  | "take on further work for the company" => fun (actor : Actor) => (.undertakeTasks actor c : Effect)
  | "the office records the replacement" => (Term.neg (.read (Q.hiredManager c manager .retained)) : Cond)

def replacement (c : Principal) (manager : String) : Norm :=
  legal_rule "2.4" "Once the office records the replacement, the outgoing manager must not take on further work for the company." using ReplacementTerms(c, manager)

phrasebook SuspendAssignmentsTerms (c : Principal) (manager : String) where
  | "the office" => Actor.office
  | "give the successor new work" => fun (who : Actor) => (.assignSuccessor who c : Effect)
  | "the office records the replacement" => (.neg (.read (Q.hiredManager c manager .retained)) : Cond)
  | "the successor has been configured" => (.read (Q.succession c manager .successorConfigured) : Cond)

def suspendAssignments (c : Principal) (manager : String) : Norm :=
  legal_rule "2.4" "If the office records the replacement and the successor has not been configured, the office must not give the successor new work." using SuspendAssignmentsTerms(c, manager)

/-!
### 2.5 Limits of authority

The manager must not act on a motion if it concerns a reserved matter. The manager must not impair the Director's authority.
-/

phrasebook ManagerReservedTerms (c : Principal) (manager : String) (m : Motion c) where
  | "The manager" => Actor.manager manager
  | "act on a motion" => fun (actor : Actor) => (.exercise actor c m : Effect)
  | "it concerns a reserved matter" => (Term.literal (reserved m.business) : Cond)

def managerReserved (c : Principal) (manager : String) (m : Motion c) : Norm :=
  legal_rule "2.5" "The manager must not act on a motion if it concerns a reserved matter." using ManagerReservedTerms(c, manager, m)

phrasebook ManagerControlTerms (c : Principal) (manager : String) where
  | "The manager" => Actor.manager manager
  | "impair the Director's authority" => fun (actor : Actor) => (.impairDirector actor c : Effect)

def managerControl (c : Principal) (manager : String) : Norm :=
  legal_rule "2.5" "The manager must not impair the Director's authority." using ManagerControlTerms(c, manager)

/-!
## III. Administrative agency
-/

/-!
### 3.1 Necessity

A task requires a human intermediary if the vendor requires a human contact, the vendor requires a human account holder, or the task is code signing without an independent nonhuman signer. The member must not delegate the task to the Administrative Agent unless the task requires a human intermediary.
-/

structure TaskRequirements where
  humanContact : Bool
  humanAccount : Bool
  independentNonhumanSigner : Bool



phrasebook NecessaryIntermediaryTerms (task : Task) (r : TaskRequirements) where
  | "A task" => task
  | "requiring a human intermediary" => fun (actor : Task) => (.necessaryIntermediary actor : Effect)
  | "the vendor requires a human contact" => (Term.literal r.humanContact : Cond)
  | "the vendor requires a human account holder" => (Term.literal r.humanAccount : Cond)
  | "the task is code signing without an independent nonhuman signer" => (Term.literal (task == .signCode && !r.independentNonhumanSigner) : Cond)

def necessaryIntermediary (task : Task) (r : TaskRequirements) : Norm :=
  legal_status "3.1" "A task requires a human intermediary if the vendor requires a human contact, the vendor requires a human account holder, or the task is code signing without an independent nonhuman signer." using NecessaryIntermediaryTerms(task, r)

phrasebook DelegationLimitTerms (c : Principal) (task : Task) (serial : Nat) (r : TaskRequirements) where
  | "The member" => Actor.memberProcedure
  | "delegate the task to the Administrative Agent" => fun (actor : Actor) => (.exercise actor c ⟨serial, .delegate task⟩ : Effect)
  | "the task requires a human intermediary" => ((necessaryIntermediary task r).condition : Cond)

def delegationLimit (c : Principal) (task : Task) (serial : Nat) (r : TaskRequirements) : Norm :=
  legal_rule "3.1" "The member must not delegate the task to the Administrative Agent unless the task requires a human intermediary." using DelegationLimitTerms(c, task, serial, r)

/-!
### 3.2 Eligible tasks

Eligible assignments comprise service of process, handling notices, managing domains, managing email, managing the shared drive, managing the GitHub organization, managing model access and code signing.
-/

phrasebook EligibleTasksTerms where
  | "Eligible assignments" => fun (_ : Task) => True
  | "service of process" => Task.service
  | "handling notices" => Task.service
  | "managing domains" => Task.domain
  | "managing email" => Task.domain
  | "managing the shared drive" => Task.drive
  | "managing the GitHub organization" => Task.gitOrg
  | "managing model access" => Task.inference
  | "code signing" => Task.signCode

theorem eligibleTasks :
  legal_fact "Eligible assignments comprise service of process, handling notices, managing domains, managing email, managing the shared drive, managing the GitHub organization, managing model access and code signing." using EligibleTasksTerms() := by
    intro task
    cases task <;> unfold EligibleTasksTerms.«Eligible assignments» <;> decide

/-!
### 3.3 Individual delegations

Once the member authorizes a specific task through the Director procedure, the Administrative Agent has power to perform that task for the company.
-/

phrasebook NecessaryTaskTerms (c : Principal) (task : Task) (serial : Nat) where
  | "the Administrative Agent" => administrativeAgent
  | "perform that task for the company" => fun (actor : Entity) => (.actAsAgent actor c ⟨serial, .delegate task⟩ : Effect)
  | "the member authorizes a specific task through the Director procedure" => ((management .launch c ⟨serial, .delegate task⟩).condition : Cond)

def necessaryTask (c : Principal) (task : Task) (serial : Nat) : Norm :=
  legal_rule "3.3" "Once the member authorizes a specific task through the Director procedure, the Administrative Agent has power to perform that task for the company." using NecessaryTaskTerms(c, task, serial)

/-!
### 3.4 Agency instruments

Each company is a grantor of authority to the Administrative Agent when its own agency grant has been executed.
-/

def agencyInstrument : Principal → Instrument
  | .operating => .agency
  | .holding => .jointAgency .holding

phrasebook AgencyTerms (company : Principal) where
  | "Each company" => company
  | "a grantor of authority to the Administrative Agent" => Effect.grantor
  | "its own agency grant has been executed" => executed (agencyInstrument company)

def companyAgency (company : Principal) : Norm :=
  legal_status "3.4" "Each company is a grantor of authority to the Administrative Agent when its own agency grant has been executed." using AgencyTerms(company)

def agencyOperating := companyAgency .operating
def agencyHolding := companyAgency .holding

/-!
## IV. Approval of changes
-/

/-!
### 4.1 Approving authority

If the Operating Company's launch agreement is in effect and the Director charter has been executed, the Administrative Agent has power to approve the proposed change. The Administrative Agent is the designated approver for office code changes, migrations to a successor provider and changes to its own role. The Administrative Agent has power to approve a migration only when autonomy has not been attained or the verifier has attested that the successor preserves Article X.
-/

def changeApprover (_ : Change) : Actor := administrativeAgent.asActor

phrasebook ApproveChangeTerms (change : Change) where
  | "the Administrative Agent" => changeApprover change
  | "approve the proposed change" => fun (actor : Actor) => (.approve actor change : Effect)
  | "the Operating Company's launch agreement is in effect" => (launchAgreement .operating : Cond)
  | "the Director charter has been executed" => (executed .directorCharter : Cond)

def approveChange (change : Change) : Norm :=
  legal_rule "4.1" "If the Operating Company's launch agreement is in effect and the Director charter has been executed, the Administrative Agent has power to approve the proposed change." using ApproveChangeTerms(change)

phrasebook ChangeApprovers (id : String) where
  | "The Administrative Agent" => administrativeAgent.asActor
  | "designated approver" => changeApprover
  | "office code changes" => Change.code id
  | "migrations to a successor provider" => Change.provider id
  | "changes to its own role" => Change.ownRole id

theorem designatedApprovers (id : String) :
  legal_fact "The Administrative Agent is the designated approver for office code changes, migrations to a successor provider and changes to its own role." using ChangeApprovers(id) := ⟨rfl, rfl, rfl⟩

theorem codeApprover (id : String) : changeApprover (.code id) = administrativeAgent.asActor := (designatedApprovers id).1
theorem providerApprover (id : String) : changeApprover (.provider id) = administrativeAgent.asActor := (designatedApprovers id).2.1
theorem roleApprover (id : String) : changeApprover (.ownRole id) = administrativeAgent.asActor := (designatedApprovers id).2.2

phrasebook MigrationLimitTerms (migration : String) where
  | "The Administrative Agent" => changeApprover (.provider migration)
  | "approve a migration" => fun (actor : Actor) => (.approve actor (.provider migration) : Effect)
  | "autonomy has been attained" => autonomous
  | "the verifier has attested that the successor preserves Article X" => (Term.read (Q.preservation migration .articlePreserved) : Cond)

def migrationLimit (migration : String) :=
  legal_limit "4.1" "The Administrative Agent has power to approve a migration only when autonomy has not been attained or the verifier has attested that the successor preserves Article X." using MigrationLimitTerms(migration)

/- A migration is approved under the 4.1 grant as narrowed by the limit. -/
def approveMigration (migration : String) : Norm :=
  (migrationLimit migration).restrict (approveChange (.provider migration)) rfl rfl

def approvalAuthority : Change → Cond
  | .provider migration => (approveMigration migration).condition
  | change => (approveChange change).condition

def timelockMinutes : Nat := 72 * 60

def publicFor (change : Change) (minutes : Nat) : Cond :=
  Term.atLeast .clock (.plus (.read (Q.publication change .publishedAt)) (.literal minutes))

phrasebook PublicationTerms (change : Change) where
  | "The publication period for a change" => change
  | "complete" => Effect.publicationComplete
  | "the same change has been public for seventy-two hours" => publicFor change timelockMinutes
  | "autonomy has been attained" => autonomous
  | "the same change has been public" => publicFor change 0

/-!
### 4.2 Publication period

The publication period for a change is complete if the same change has been public for seventy-two hours. The publication period for a change is complete if autonomy has not been attained and the same change has been public.
-/

def fullPublication (change : Change) : Norm :=
  legal_status "4.2" "The publication period for a change is complete if the same change has been public for seventy-two hours." using PublicationTerms(change)

def foundingPublication (change : Change) : Norm :=
  legal_status "4.2" "The publication period for a change is complete if autonomy has not been attained and the same change has been public." using PublicationTerms(change)

/- Unknown autonomy cannot satisfy the founding rule, so the change waits
for the full period. -/
def publicationComplete (change : Change) : Cond :=
  .either (fullPublication change).condition (foundingPublication change).condition

/-!
### 4.3 Effect of a change

A change takes effect when the Administrative Agent has authority to approve it, the Administrative Agent has signed it, and the publication period for the same change is complete.
-/

phrasebook EffectiveChangeTerms (change : Change) where
  | "A change" => change
  | "effective" => fun (actor : Change) => (.effective actor : Effect)
  | "the Administrative Agent has authority to approve it" => approvalAuthority change
  | "the Administrative Agent has signed it" => (Term.read (Q.approval change .signedApproval) : Cond)
  | "the publication period for the same change is complete" => publicationComplete change

def effectiveChange (change : Change) : Norm :=
  legal_status "4.3" "A change takes effect when the Administrative Agent has authority to approve it, the Administrative Agent has signed it, and the publication period for the same change is complete." using EffectiveChangeTerms(change)

def clearedChange (change : Change) : Cond := (effectiveChange change).condition

/-!
## V. Trust administration
-/

/-!
### 5.1 Settlor powers

Once the trust instrument has been executed, the Operating Company has power to amend the trust and to revoke it.
-/

phrasebook SettlorTerms where
  | "the Operating Company" => Actor.operating
  | "amend the trust" => Effect.amendTrust
  | "revoke it" => Effect.revokeTrust
  | "the trust instrument has been executed" => executed .trust

legal_pair "5.1" "Once the trust instrument has been executed, the Operating Company has power to amend the trust and to revoke it."
    (settlor, revoke) : Norm using SettlorTerms()

/-!
### 5.2 Trustee succession

A person has power to administer the trust if the trust instrument has been executed and that person serves as manager of the Administrative Agent.
-/

phrasebook TrusteeTerms (person : String) where
  | "A person" => person
  | "administer the trust" => fun (actor : String) => (.trustAdministration actor : Effect)
  | "the trust instrument has been executed" => (executed .trust : Cond)
  | "that person serves as manager of the Administrative Agent" => (Term.read (Q.incumbency person .agentCompanyManager) : Cond)

def trustee (person : String) : Norm :=
  legal_rule "5.2" "A person has power to administer the trust if the trust instrument has been executed and that person serves as manager of the Administrative Agent." using TrusteeTerms(person)

/-!
### 5.3 Conflicted payments

The trustee may pay the Administrative Agent when the trust instrument authorizes the conflicted payment. The trustee may pay the Administrative Agent only while the trustee holds office.
-/

/-- Names the person whose incumbency must be established under clause 5.2. -/
structure TrusteeReference where
  person : String

phrasebook TrustNouns (person : String) (payment : Nat) where
  | "the trustee" => TrusteeReference.mk person
  | "the Administrative Agent" => administrativeAgent
  | "the trust instrument" => Instrument.trust
  | "the conflicted payment" => payment

def conflictAuthority (instrument : Instrument) (payment : Nat) : Cond :=
  .named "5.3" s!"{display instrument}, payment {payment}" Issue.payAgent.unresolved

phrasebook TrustVerbs (person : String) (payment : Nat) where
  | "pay" => fun (payer : TrusteeReference) (payee : Entity) =>
      Effect.trustPayment payer.person payee payment
  | "holds office" => fun (holder : TrusteeReference) => (trustee holder.person).condition
  | "authorizes" => conflictAuthority

def instrumentPayment (person : String) (payment : Nat) : Norm :=
  legal_rule "5.3" "The trustee may pay the Administrative Agent when the trust instrument authorizes the conflicted payment." composing TrustNouns with TrustVerbs(person, payment)

def trusteePaymentLimit (person : String) (payment : Nat) : LegalEnglish.Limit Q Effect :=
  legal_limit "5.3" "The trustee may pay the Administrative Agent only while the trustee holds office." composing TrustNouns with TrustVerbs(person, payment)

def payAgent (person : String) (payment : Nat) : Norm :=
  (trusteePaymentLimit person payment).restrict (instrumentPayment person payment) rfl rfl

/-!
### 5.4 Trust cash

Trust cash is included in the combined cash valuation.
-/

phrasebook TrustCashIncludedTerms where
  | "Trust cash" => Owner.trust
  | "the combined cash valuation" => cashValuationOwners

theorem trustCashIncluded :
  legal_fact "Trust cash is included in the combined cash valuation." using TrustCashIncludedTerms() := by decide

/-!
## VI. Receivership
-/

/-!
### 6.1 Halt and delivery

If the halt protocol has been executed and the court orders delivery to a named receiver, the key holders must halt operations and deliver the assets to that receiver.
-/

phrasebook HaltTerms (id : Nat) (receiver : String) where
  | "the key holders" => Actor.keyHolders
  | "halt operations" => fun who => Effect.stop who id receiver
  | "deliver the assets to that receiver" => fun who => Effect.deliver who id receiver
  | "the halt protocol has been executed" => executed .haltProtocol
  | "the court orders delivery to a named receiver" => (Term.read (Q.order id receiver .haltAndDeliver) : Cond)

legal_pair "6.1" "If the halt protocol has been executed and the court orders delivery to a named receiver, the key holders must halt operations and deliver the assets to that receiver."
    (stopOperations, halt) (id : Nat) (receiver : String) : Norm using HaltTerms(id, receiver)

/-!
### 6.2 Release of assets

The key holders may release the assets to the named receiver if the halt order applies and the court directs release to that receiver.
-/

phrasebook ReleaseTerms (id : Nat) (receiver : String) where
  | "The key holders" => Actor.keyHolders
  | "release the assets to the named receiver" => fun (actor : Actor) => (.release actor id receiver : Effect)
  | "the halt order applies" => ((halt id receiver).condition : Cond)
  | "the court directs release to that receiver" => (Term.read (Q.order id receiver .release) : Cond)

def release (id : Nat) (receiver : String) : Norm :=
  legal_rule "6.2" "The key holders may release the assets to the named receiver if the halt order applies and the court directs release to that receiver." using ReleaseTerms(id, receiver)

/-!
### 6.3 Private records

The key holders must preserve the keys to private records. The key holders may give the named receiver a private record if the halt order applies and the request under that order identifies the record sought by that receiver.
-/

phrasebook PreserveKeysTerms where
  | "The key holders" => Actor.keyHolders
  | "preserve the keys to private records" => fun (actor : Actor) => (.preserveKeys actor : Effect)

def preserveKeys : Norm :=
  legal_rule "6.3" "The key holders must preserve the keys to private records." using PreserveKeysTerms()

phrasebook PrivateRecordTerms (id request : Nat) (receiver record : String) where
  | "The key holders" => Actor.keyHolders
  | "give the named receiver a private record" => fun (actor : Actor) => (.disclose actor id request receiver record : Effect)
  | "the halt order applies" => ((halt id receiver).condition : Cond)
  | "the request under that order identifies the record sought by that receiver" => (Term.read (Q.access id request receiver record .recordRequested) : Cond)

def privateRecord (id request : Nat) (receiver record : String) : Norm :=
  legal_rule "6.3" "The key holders may give the named receiver a private record if the halt order applies and the request under that order identifies the record sought by that receiver." using PrivateRecordTerms(id, request, receiver, record)

/-!
## VII. Continuing duties
-/

/-!
### 7.1 Customer obligations

Once a customer pays for a certificate, the Operating Company must issue it as a signed entry in the company log. Once a customer pays for a print order, the company must fulfill it through its print provider. If an order fails, the company must refund it. The company must keep customer data confidential while it holds that data. If the company receives a deletion request and the deletion terms have been settled, the company must delete the customer data covered by that request.
-/

phrasebook CertificateDutyTerms (id : Nat) where
  | "the Operating Company" => Entity.operating
  | "issue it as a signed entry in the company log" => fun (actor : Entity) => (.perform actor (.certificate id) : Effect)
  | "a customer pays for a certificate" => (Term.read (Q.sale id .certificatePaid) : Cond)

def certificateDuty (id : Nat) : Norm :=
  legal_rule "7.1" "Once a customer pays for a certificate, the Operating Company must issue it as a signed entry in the company log." using CertificateDutyTerms(id)

phrasebook PrintDutyTerms (id : Nat) where
  | "the company" => Entity.operating
  | "fulfill it through its print provider" => fun (actor : Entity) => (.perform actor (.print id) : Effect)
  | "a customer pays for a print order" => (Term.read (Q.sale id .printPaid) : Cond)

def printDuty (id : Nat) : Norm :=
  legal_rule "7.1" "Once a customer pays for a print order, the company must fulfill it through its print provider." using PrintDutyTerms(id)

phrasebook RefundDutyTerms (id : Nat) where
  | "the company" => Entity.operating
  | "refund it" => fun (actor : Entity) => (.perform actor (.refund id) : Effect)
  | "an order fails" => (Term.read (Q.sale id .orderFailed) : Cond)

def refundDuty (id : Nat) : Norm :=
  legal_rule "7.1" "If an order fails, the company must refund it." using RefundDutyTerms(id)

phrasebook PrivacyDutyTerms (id : Nat) where
  | "The company" => Entity.operating
  | "keep customer data confidential" => fun (actor : Entity) => (.perform actor (.privacy id) : Effect)
  | "it holds that data" => (Term.read (Q.customerData id .held) : Cond)

def privacyDuty (id : Nat) : Norm :=
  legal_rule "7.1" "The company must keep customer data confidential while it holds that data." using PrivacyDutyTerms(id)

phrasebook DeletionDutyTerms (id : Nat) where
  | "the company" => Entity.operating
  | "delete the customer data covered by that request" => fun (actor : Entity) => (.perform actor (.deletion id) : Effect)
  | "the company receives a deletion request" => (Term.read (Q.deletionRequest id .received) : Cond)
  | "the deletion terms have been settled" => (Issue.deletion.unresolved : Cond)

def deletionDuty (id : Nat) : Norm :=
  legal_rule "7.1" "If the company receives a deletion request and the deletion terms have been settled, the company must delete the customer data covered by that request." using DeletionDutyTerms(id)

/-!
### 7.2 Annual obligations

The Holding Company must pay each entity's annual Delaware tax when it falls due. The Administrative Agent must renew each entity's registered agent when renewal falls due.
-/

phrasebook AnnualTaxDutyTerms (e : Entity) (year : Nat) where
  | "The Holding Company" => Entity.holding
  | "pay each entity's annual Delaware tax" => fun (actor : Entity) => (.perform actor (.annualTax e year) : Effect)
  | "it falls due" => (Term.read (Q.calendar e year .annualTaxDue) : Cond)

def annualTaxDuty (e : Entity) (year : Nat) : Norm :=
  legal_rule "7.2" "The Holding Company must pay each entity's annual Delaware tax when it falls due." using AnnualTaxDutyTerms(e, year)

phrasebook RenewalDutyTerms (e : Entity) (year : Nat) where
  | "The Administrative Agent" => administrativeAgent
  | "renew each entity's registered agent" => fun (actor : Entity) => (.perform actor (.renewal e year) : Effect)
  | "renewal falls due" => (Term.read (Q.calendar e year .agentRenewalDue) : Cond)

def renewalDuty (e : Entity) (year : Nat) : Norm :=
  legal_rule "7.2" "The Administrative Agent must renew each entity's registered agent when renewal falls due." using RenewalDutyTerms(e, year)

def duty : Obligation → Norm
  | .certificate id => certificateDuty id
  | .print id => printDuty id
  | .refund id => refundDuty id
  | .privacy id => privacyDuty id
  | .deletion id => deletionDuty id
  | .annualTax e year => annualTaxDuty e year
  | .renewal e year => renewalDuty e year

/-!
### 7.3 Discharge

An obligation is discharged by performance when the record shows that it has been performed. The duties outstanding after a halt are the duties outstanding before it.
-/

phrasebook DischargeTerms (d : Obligation) where
  | "An obligation" => d
  | "discharged by performance" => fun (actor : Obligation) => (.discharged actor : Effect)
  | "the record shows that it has been performed" => (Term.read (Q.performance d .performed) : Cond)

def discharge (d : Obligation) : Norm :=
  legal_status "7.3" "An obligation is discharged by performance when the record shows that it has been performed." using DischargeTerms(d)

def DutyHistory (b : Book) (v : View Unit) :=
  Workflow (fun d => Established b v (duty d).condition)
    (fun d r => r = .discharged ∧ Established b v (discharge d).condition)
    (fun _ _ => False)

def dutiesAfterHalt (ds : List Obligation) := ds

def preserveAfterHalt (b : Book) (v : View Unit) (ds : List Obligation) :
    DutyHistory b v ds (dutiesAfterHalt ds) := .unchanged ds

phrasebook HaltDischargeTerms where
  | "The duties outstanding after a halt" => dutiesAfterHalt
  | "the duties outstanding before it" => id (α := List Obligation)

theorem haltDischarge :
  legal_fact "The duties outstanding after a halt are the duties outstanding before it." using HaltDischargeTerms() := rfl

-- Article VIII below is superseded by Article VIII of Charter.lean. It is kept because the checks still read it.
/-!
## VIII. Property and distributions
-/

/-!
### 8.1 Title to assets

The Operating Company is the recorded owner of each order address and the operating wallet. The Holding Company is the recorded owner of the holding wallet. The Administrative Agent is the recorded owner of the administrative dollar account. The trust is the recorded owner of the trust account. No owner is recorded for the office treasury, the overflow wallet and the gas reserve.
-/

def scheduledOwner : Asset → Option Owner
  | .orderAddress _ | .operatingWallet => some (.entity .operating)
  | .holdingWallet => some (.entity .holding)
  | .agentCompanyUSD => some (.entity administrativeAgent)
  | .trustUSD => some .trust
  | .treasury | .overflow | .gas => none

phrasebook RecordedTitles (id : Nat) where
  | "recorded owner" => scheduledOwner
  | "The Operating Company" => (some (.entity .operating) : Option Owner)
  | "The Holding Company" => (some (.entity .holding) : Option Owner)
  | "The Administrative Agent" => (some (.entity administrativeAgent) : Option Owner)
  | "The trust" => (some .trust : Option Owner)
  | "No owner" => (none : Option Owner)
  | "each order address" => Asset.orderAddress id
  | "the operating wallet" => Asset.operatingWallet
  | "the holding wallet" => Asset.holdingWallet
  | "the administrative dollar account" => Asset.agentCompanyUSD
  | "the trust account" => Asset.trustUSD
  | "the office treasury" => Asset.treasury
  | "the overflow wallet" => Asset.overflow
  | "the gas reserve" => Asset.gas

theorem operatingTitles (id : Nat) :
  legal_fact "The Operating Company is the recorded owner of each order address and the operating wallet." using RecordedTitles(id) := ⟨rfl, rfl⟩

theorem holdingTitle :
  legal_fact "The Holding Company is the recorded owner of the holding wallet." using RecordedTitles(0) := rfl

theorem agentTitle :
  legal_fact "The Administrative Agent is the recorded owner of the administrative dollar account." using RecordedTitles(0) := rfl

theorem trustTitle :
  legal_fact "The trust is the recorded owner of the trust account." using RecordedTitles(0) := rfl

theorem undeterminedTitles :
  legal_fact "No owner is recorded for the office treasury, the overflow wallet and the gas reserve." using RecordedTitles(0) := ⟨rfl, rfl, rfl⟩

theorem orderTitle (id : Nat) : scheduledOwner (.orderAddress id) = some (.entity .operating) := (operatingTitles id).1
theorem operatingTitle : scheduledOwner .operatingWallet = some (.entity .operating) := (operatingTitles 0).2
theorem treasuryTitle : scheduledOwner .treasury = none := undeterminedTitles.1
theorem overflowTitle : scheduledOwner .overflow = none := undeterminedTitles.2.1
theorem gasTitle : scheduledOwner .gas = none := undeterminedTitles.2.2

/-!
### 8.2 Charitable overflow

The distribution threshold is two hundred fifty thousand dollars. The combined value of the holdings is the value of crypto as determined by the office plus the cash balance reported by the bank. If combined holdings exceed the distribution threshold, the excess is payable to GiveDirectly through Endaoment. The member must not amend the charitable overflow rule.
-/

def overflowThresholdCents : Nat := 25000000

phrasebook HoldingsCentsTerms (snapshot : Nat) where
  | "office-valued crypto" => (.read (Q.cryptoHoldings snapshot .usdCents) : Term Q (.quantity .cents))
  | "bank-reported cash" => (.read (Q.cashHoldings snapshot .usdCents) : Term Q (.quantity .cents))

def holdingsCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  legal_quantity "office-valued crypto plus bank-reported cash" using HoldingsCentsTerms(snapshot)

phrasebook OverflowTriggeredTerms (snapshot : Nat) where
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))

def overflowTriggered (snapshot : Nat) : Cond :=
  legal_condition "combined holdings exceed the distribution threshold" using OverflowTriggeredTerms(snapshot)

phrasebook OverflowCentsTerms (snapshot : Nat) where
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))

def overflowCents (snapshot : Nat) : Term Q (.quantity .cents) :=
  legal_quantity "combined holdings minus the distribution threshold" using OverflowCentsTerms(snapshot)

phrasebook ThresholdAmountTerms where
  | "The distribution threshold" => overflowThresholdCents
  | "two hundred fifty thousand dollars" => 250_000 * 100

theorem thresholdAmount :
  legal_fact "The distribution threshold is two hundred fifty thousand dollars." using ThresholdAmountTerms() := rfl

phrasebook ValuationSourcesTerms (snapshot : Nat) where
  | "The combined value of the holdings" => holdingsCents snapshot
  | "the value of crypto as determined by the office" => (.read (Q.cryptoHoldings snapshot .usdCents) : Term Q (.quantity .cents))
  | "the cash balance reported by the bank" => (.read (Q.cashHoldings snapshot .usdCents) : Term Q (.quantity .cents))

theorem valuationSources (snapshot : Nat) :
  legal_fact "The combined value of the holdings is the value of crypto as determined by the office plus the cash balance reported by the bank." using ValuationSourcesTerms(snapshot) := rfl

def allocationAmount : Effect → Option (Term Q (.quantity .cents))
  | .allocation _ _ (.forSnapshot valuation) => some (overflowCents valuation)
  | _ => none

phrasebook OverflowAllocationTerms (snapshot : Nat) where
  | "the excess" => ValuationExcess.forSnapshot snapshot
  | "payable to GiveDirectly through Endaoment" => fun (excess : ValuationExcess) => (.allocation "27-1661997" "Endaoment" excess : Effect)
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))

def overflowAllocation (snapshot : Nat) : Norm :=
  legal_status "8.2" "If combined holdings exceed the distribution threshold, the excess is payable to GiveDirectly through Endaoment." using OverflowAllocationTerms(snapshot)

phrasebook EntrenchmentTerms where
  | "The member" => Actor.memberProcedure
  | "amend the charitable overflow rule" => fun (actor : Actor) => (.amendOverflow actor : Effect)

def entrenchment : Norm :=
  legal_rule "8.2" "The member must not amend the charitable overflow rule." using EntrenchmentTerms()

/-!
### 8.3 Distribution

The office may distribute the excess only when combined holdings exceed the distribution threshold and title to those holdings has been settled.
-/

phrasebook OverflowDistributionTerms (snapshot : Nat) where
  | "The office" => Actor.office
  | "distribute the excess" => fun (actor : Actor) => (.distribute actor snapshot : Effect)
  | "combined holdings" => holdingsCents snapshot
  | "the distribution threshold" => (.literal overflowThresholdCents : Term Q (.quantity .cents))
  | "title to those holdings has been settled" => (Issue.treasuryTitle.unresolved : Cond)

def distributionLimit (snapshot : Nat) : LegalEnglish.Limit Q Effect :=
  legal_limit "8.3" "The office may distribute the excess only when combined holdings exceed the distribution threshold and title to those holdings has been settled." using OverflowDistributionTerms(snapshot)

def distributableOverflow (snapshot : Nat) : Cond := (distributionLimit snapshot).required

/-!
## IX. Representation and public acts
-/

/-!
### 9.1 Representation of the Administrative Agent

Once the Administrative Agent has executed its operating agreement, the Founding Member has power to bind it.
-/

phrasebook BindAgentTerms where
  | "the Founding Member" => Actor.founder
  | "bind it" => fun (actor : Actor) => (.bindAgent actor : Effect)
  | "the Administrative Agent has executed its operating agreement" => (executed .agentCompanyAgreement : Cond)

def bindAgent : Norm :=
  legal_rule "9.1" "Once the Administrative Agent has executed its operating agreement, the Founding Member has power to bind it." using BindAgentTerms()

/-!
### 9.2 Federal designations

Once an entity has executed its federal designation, the Founding Member is its responsible party for federal tax identification.
-/

phrasebook EinPartyTerms (e : Entity) where
  | "the Founding Member" => Actor.founder
  | "its responsible party for federal tax identification" => fun (actor : Actor) => (.einParty actor e : Effect)
  | "an entity has executed its federal designation" => (executed (.federalDesignation e) : Cond)

def einParty (e : Entity) : Norm :=
  legal_status "9.2" "Once an entity has executed its federal designation, the Founding Member is its responsible party for federal tax identification." using EinPartyTerms(e)

/-!
### 9.3 Public acts

Once a dissolution decree has been entered for an entity, the Court of Chancery is the source of that decree. Once cancellation of an entity's certificate has been entered, the Attorney General is the source of that cancellation.
-/

phrasebook JudicialDecreeTerms (id : Nat) (c : Entity) where
  | "the Court of Chancery" => Actor.chancery
  | "the source of that decree" => fun (actor : Actor) => (.judicialDecree actor id c : Effect)
  | "a dissolution decree has been entered for an entity" => (Term.read (Q.publicAct id c .decreeEntered) : Cond)

def judicialDecree (id : Nat) (c : Entity) : Norm :=
  legal_status "9.3" "Once a dissolution decree has been entered for an entity, the Court of Chancery is the source of that decree." using JudicialDecreeTerms(id, c)

phrasebook CancellationTerms (id : Nat) (c : Entity) where
  | "the Attorney General" => Actor.attorneyGeneral
  | "the source of that cancellation" => fun (actor : Actor) => (.cancelCertificate actor id c : Effect)
  | "cancellation of an entity's certificate has been entered" => (Term.read (Q.publicAct id c .cancellationEntered) : Cond)

def cancellation (id : Nat) (c : Entity) : Norm :=
  legal_status "9.3" "Once cancellation of an entity's certificate has been entered, the Attorney General is the source of that cancellation." using CancellationTerms(id, c)

/-!
## X. The office
-/

/-!
### 10.1 Office keys

A key counts as an office key if the verifier has attested that the key belongs to an instance of the measurement and the measurement has taken effect.
-/

phrasebook OfficeKeyTerms (key measurement : String) where
  | "A key" => key
  | "an office key" => fun (k : String) => (.officeKey k measurement : Effect)
  | "the verifier has attested that the key belongs to an instance of the measurement" => (Term.read (Q.attestation key measurement .boundToInstance) : Cond)
  | "the measurement has taken effect" => clearedChange (.code measurement)

def officeKey (key measurement : String) : Norm :=
  legal_rule "10.1" "A key counts as an office key if the verifier has attested that the key belongs to an instance of the measurement and the measurement has taken effect." using OfficeKeyTerms(key, measurement)

/-!
### 10.2 Isolation

Once autonomy has been attained, the office must keep its keys beyond the reach of every individual. Once autonomy has been attained, the office must keep its code beyond the reach of every individual except through Article IV.
-/

phrasebook IsolationTerms where
  | "the office" => Actor.office
  | "keep its keys beyond the reach of every individual" => fun (actor : Actor) => (.officeDuty actor .guardKeys : Effect)
  | "keep its code beyond the reach of every individual except through Article IV" => fun (actor : Actor) => (.officeDuty actor .guardCode : Effect)
  | "autonomy has been attained" => autonomous

def guardKeys : Norm :=
  legal_rule "10.2" "Once autonomy has been attained, the office must keep its keys beyond the reach of every individual." using IsolationTerms()

def guardCode : Norm :=
  legal_rule "10.2" "Once autonomy has been attained, the office must keep its code beyond the reach of every individual except through Article IV." using IsolationTerms()

/-!
### 10.3 Records

Once autonomy has been attained, the office must sign every action into the company log. Once autonomy has been attained, the office must encrypt each private record to the key holders.
-/

phrasebook RecordTerms where
  | "the office" => Actor.office
  | "sign every action into the company log" => fun (actor : Actor) => (.officeDuty actor .recordActions : Effect)
  | "encrypt each private record to the key holders" => fun (actor : Actor) => (.officeDuty actor .encryptPrivate : Effect)
  | "autonomy has been attained" => autonomous

def recordActions : Norm :=
  legal_rule "10.3" "Once autonomy has been attained, the office must sign every action into the company log." using RecordTerms()

def encryptPrivate : Norm :=
  legal_rule "10.3" "Once autonomy has been attained, the office must encrypt each private record to the key holders." using RecordTerms()

/-!
### 10.4 Certification

Once autonomy has been attained, the office must make each vendor call through an adapter that checks the call's certificate against this charter.
-/

phrasebook CertificationTerms where
  | "the office" => Actor.office
  | "make each vendor call through an adapter that checks the call's certificate against this charter" => fun (actor : Actor) => (.officeDuty actor .certifyCalls : Effect)
  | "autonomy has been attained" => autonomous

def certifyCalls : Norm :=
  legal_rule "10.4" "Once autonomy has been attained, the office must make each vendor call through an adapter that checks the call's certificate against this charter." using CertificationTerms()

/-!
## XI. Compliance
-/

/-!
### 11.1 Compliance policy

Each company must follow the compliance policy. A clause of the compliance policy is superior to each clause of this charter. A definition in this charter is superior to each definition in the compliance policy.
-/

/- The compliance policy is the AML and Sanctions Compliance Policy in
`Charter/Sanctions.lean`. Rules and definitions rank in opposite directions:
a policy rule beats a charter rule, and a charter definition beats a policy
definition. -/
def principalActor : Principal → Actor | .holding => .holding | .operating => .operating

phrasebook CompliancePolicyTerms (c : Principal) (clause : String) where
  | "Each company" => principalActor c
  | "follow the compliance policy" => fun (actor : Actor) => (.followPolicy actor : Effect)
  | "A clause of the compliance policy" => clause
  | "superior to each clause of this charter" => fun (policyClause : String) => (.superior policyClause : Effect)
  | "A definition in this charter" => clause
  | "superior to each definition in the compliance policy" => fun (term : String) => (.superiorDefinition term : Effect)

def followPolicy (c : Principal) : Norm :=
  legal_rule "11.1" "Each company must follow the compliance policy." using CompliancePolicyTerms(c, "")

def policySuperior (clause : String) : Norm :=
  legal_status "11.1" "A clause of the compliance policy is superior to each clause of this charter." using CompliancePolicyTerms(.operating, clause)

def definitionPrecedence (term : String) : Norm :=
  legal_status "11.1" "A definition in this charter is superior to each definition in the compliance policy." using CompliancePolicyTerms(.operating, term)

/- Clause and term identifiers name their document, since the charter and the
policy number their clauses the same way. -/
def charterClause (n : String) := s!"charter {n}"
def policyClause (n : String) := s!"compliance policy {n}"

/- Clause 11.1 as a priority order: every policy rule outranks every charter
rule, and nothing in the charter outranks a policy rule. -/
def policyOrder (policy charter : List String) : List Priority :=
  policy.flatMap fun p => charter.map fun c => ⟨policyClause p, charterClause c⟩

/- The terms this charter defines or fixes. Clause 11.1 makes these prevail,
so the compliance policy may use them but may not define them again. -/
def charterTerms : List String := ["company", "companies", "entity", "entities", "the three entities",
  "the Holding Company", "the Operating Company", "the Administrative Agent", "the Founding Member",
  "the office", "the Director", "the manager", "the member", "Reserved matters", "Eligible assignments",
  "office key", "autonomous", "the distribution threshold", "the combined value of the holdings",
  "the publication period", "the key holders", "the trust", "Proviso reading"]

/-!
### 11.2 Governing text

“Proviso reading” means the readings that the pinned version of Proviso gives a sentence. The English text of this charter is superior to its Proviso reading.
-/

/- English governs because the English text carries obligations that the
Proviso reading does not yet capture, such as deadlines in business days. A
difference between the two is a defect in the reading, fixed through Article IV. -/
def provisoVersion : String := "the Legislation package pinned in this repository's lake-manifest.json"

phrasebook GoverningTextTerms where
  | "the readings that the pinned version of Proviso gives a sentence" => provisoVersion
  | "The English text of this charter" => "charter"
  | "superior to its Proviso reading" => fun (document : String) => (.superiorText document : Effect)

def provisoReading :=
  legal_definition "11.2" "“Proviso reading” means the readings that the pinned version of Proviso gives a sentence." using GoverningTextTerms()

def englishGoverns : Norm :=
  legal_status "11.2" "The English text of this charter is superior to its Proviso reading." using GoverningTextTerms()

/-!
### 11.3 Signed entries

Once the designation schedule names the operator as the Founding Member, an operator entry counts as the Founding Member's written act if the operator's registered key signed it.
-/

/- The record verifier checks each signature (`signedEntry`) and keeps the
registry of operator keys (`operatorKey`). The DSL cannot yet join a
signature to the key inside one receipt, so the record verifier admits a
signature only for a key registered to the entry's operator. -/
phrasebook SignedEntryTerms (operator key entry : String) where
  | "an operator entry" =>
      (⟨entry, .read (Q.signedEntry entry key .verified)⟩ : LegalEnglish.Evidenced Q String)
  | "the Founding Member's written act" => fun (e : String) => (.founderWriting e : Effect)
  | "the designation schedule names the operator as the Founding Member" => (Term.read (Q.designation operator .foundingMember) : Cond)
  | "the operator's registered key signed it" => (Term.read (Q.operatorKey operator key .registered) : Cond)

def signedEntry (operator key entry : String) : Norm :=
  legal_recognition "11.3" "Once the designation schedule names the operator as the Founding Member, an operator entry counts as the Founding Member's written act if the operator's registered key signed it." using SignedEntryTerms(operator, key, entry)

/- Who may bind each entity today, from clauses 1.1 and 9.1. The Founding
Member binds the Holding Company; the Holding Company, acting by the Founding
Member, binds the Operating Company; the Founding Member binds the
Administrative Agent. After the handover none of these hold, and the launch
edition's procedure governs. -/
def bindingPower (serial : Nat) : Entity → Cond
  | .holding => (currentBind .holding serial).condition
  | .operating => .both (currentBind .holding serial).condition (currentBind .operating serial).condition
  | .agentCompany => bindAgent.condition

/- What a signing certificate proves before an operator signs for an entity:
the operator is the Founding Member, the key is registered to the operator, and
the Founding Member may bind that entity. The signature itself is the record
verifier's check. -/
def signingAuthority (e : Entity) (serial : Nat) (operator key : String) : Cond :=
  .both (.read (Q.designation operator .foundingMember))
    (.both (.read (Q.operatorKey operator key .registered)) (bindingPower serial e))

end Charter
