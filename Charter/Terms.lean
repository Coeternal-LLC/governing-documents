import Law.Core.Drafting
import Law.Core.RecordBook
import Law.Modules.Proviso
namespace Charter
open Legislation

inductive Principal | holding | operating deriving Repr, DecidableEq
inductive Entity | holding | operating | agentCompany deriving Repr, DecidableEq
inductive Edition | current | launch deriving Repr, DecidableEq
inductive Actor | founder | holding | operating | agentCompany | memberProcedure | director | manager (name : String)
  | office | keyHolders | chancery | attorneyGeneral | receiver (name : String) deriving Repr, DecidableEq
/-- The same designated entity appears as a payee, an actor and a property owner. -/
def administrativeAgent : Entity := .agentCompany

def Entity.asActor : Entity → Actor
  | .holding => .holding
  | .operating => .operating
  | .agentCompany => .agentCompany

/-- Places the compliance policy tells apart. A place the policy blocks needs its own name here. -/
inductive Place | cuba | iran | northKorea | crimea | donetsk | luhansk | russia | belarus | elsewhere
  deriving Repr, DecidableEq
/- Russia and Belarus are not under a full OFAC embargo. They are blocked here because shipping
goods there can need a Commerce Department export license, and the United States bars certain IT
and cloud services to Russia. -/
def blocked : Place → Bool
  | .elsewhere => false
  | _ => true
def Place.all : List Place := [.cuba, .iran, .northKorea, .crimea, .donetsk, .luhansk, .russia, .belarus, .elsewhere]
theorem Place.all_complete (p : Place) : p ∈ Place.all := by cases p <;> decide

inductive Task | service | domain | drive | gitOrg | inference | signCode deriving Repr, DecidableEq
inductive Business (c : Principal)
  | bind | amendAgreement | dissolve | delegate (task : Task)
  | transferInterest (holdingOnly : c = .holding)
  | retainManager (manager : String) | replaceManager (manager : String) | appointSuccessor (manager : String)
  deriving Repr, DecidableEq
structure Motion (c : Principal) where
  serial : Nat
  business : Business c
  deriving Repr, DecidableEq
inductive Change | code (digest : String) | provider (migration : String) | ownRole (digest : String)
  deriving Repr, DecidableEq
inductive Instrument | agreement (c : Principal) (edition : Edition) | directorCharter | agency
  | recognition (c : Principal) | jointAgency (c : Principal) | agentCompanyAgreement | trust | haltProtocol | federalDesignation (e : Entity) | externalOrder (caseId : Nat) | designationSchedule deriving Repr, DecidableEq
inductive Issuer | custodian (i : Instrument) | office | director | agentCompany | court | vendor | customer
  | merchant | agent | managerRegister | memberRegister | bank | verifier | ofac | companyRecord deriving Repr, DecidableEq
/-- Standing duties of the office once the companies are autonomous. -/
inductive OfficeDuty | guardKeys | guardCode | recordActions | encryptPrivate | certifyCalls | signDecisions | keepRegister
  deriving Repr, DecidableEq
inductive Obligation | certificate (order : Nat) | print (order : Nat) | refund (order : Nat)
  | privacy (customer : Nat) | deletion (request : Nat) | annualTax (entity : Entity) (year : Nat)
  | renewal (entity : Entity) (year : Nat) deriving Repr, DecidableEq

/- Readable names for the explain traces. Equality and evidence keys are unchanged. -/
instance : SubjectLabel Principal := ⟨fun | .holding => "Holding Company" | .operating => "Operating Company"⟩
instance : SubjectLabel Entity := ⟨fun | .holding => "Holding Company" | .operating => "Operating Company" | .agentCompany => "Administrative Agent"⟩
instance : SubjectLabel Edition := ⟨fun | .current => "current" | .launch => "launch"⟩
instance : SubjectLabel Actor := ⟨fun
  | .founder => "Founding Member" | .holding => "Holding Company" | .operating => "Operating Company" | .agentCompany => "Administrative Agent"
  | .memberProcedure => "member procedure" | .director => "Director" | .manager n => s!"manager {n}"
  | .office => "office" | .keyHolders => "key holders" | .chancery => "Court of Chancery" | .attorneyGeneral => "Attorney General"
  | .receiver n => s!"receiver {n}"⟩
instance : SubjectLabel Task := ⟨fun
  | .service => "service and notices" | .domain => "domain and email" | .drive => "shared drive"
  | .gitOrg => "GitHub organization" | .inference => "model access" | .signCode => "code signing"⟩
instance : SubjectLabel (Business c) := ⟨fun
  | .bind => "bind the company" | .amendAgreement => "amend the agreement" | .dissolve => "dissolve"
  | .delegate t => s!"delegate {display t} to Administrative Agent" | .transferInterest _ => "transfer the interest"
  | .retainManager m => s!"retain {m}" | .replaceManager m => s!"replace {m}"
  | .appointSuccessor m => s!"appoint {m} as manager"⟩
instance : SubjectLabel (Motion c) := ⟨fun m => s!"motion {m.serial}, {display m.business}"⟩
instance : SubjectLabel Change := ⟨fun
  | .code d => s!"code change {d}" | .provider m => s!"provider migration {m}" | .ownRole d => s!"change to Administrative Agent's role {d}"⟩
instance : SubjectLabel Instrument := ⟨fun
  | .agreement c e => s!"{display c} {display e} agreement" | .directorCharter => "Director charter"
  | .agency => "Operating Company's agency grant to Administrative Agent" | .recognition c => s!"{display c} record recognition"
  | .jointAgency c => s!"{display c} agency grant to Administrative Agent" | .agentCompanyAgreement => "Administrative Agent agreement"
  | .trust => "trust instrument" | .haltProtocol => "halt protocol"
  | .federalDesignation e => s!"{display e} EIN designation" | .externalOrder n => s!"court record {n}"
  | .designationSchedule => "designation schedule"⟩
instance : SubjectLabel Issuer := ⟨fun
  | .custodian i => s!"custodian of {display i}" | .office => "office" | .director => "Director" | .agentCompany => "Administrative Agent"
  | .court => "court" | .vendor => "vendor" | .customer => "customer" | .merchant => "merchant"
  | .agent => "registered agent" | .managerRegister => "Administrative Agent manager register"
  | .memberRegister => "member register" | .bank => "bank" | .verifier => "attestation verifier"
  | .ofac => "Office of Foreign Assets Control" | .companyRecord => "company record verifier"⟩
instance : SubjectLabel Obligation := ⟨fun
  | .certificate n => s!"certificate for order {n}" | .print n => s!"print order {n}" | .refund n => s!"refund for order {n}"
  | .privacy n => s!"confidentiality for customer {n}" | .deletion n => s!"deletion request {n}"
  | .annualTax e y => s!"{display e} annual tax {y}" | .renewal e y => s!"{display e} agent renewal {y}"⟩

def performanceIssuer : Obligation → Issuer
  | .annualTax .. | .renewal .. => .agent
  | _ => .merchant

/-- Acts regulated by the sanctions policy. Each names the transaction, period or change it concerns. -/
inductive SanctionsAct
  | completeSale (txn : Nat) | makePayment (txn : Nat) | updateLists
  | holdFunds (txn : Nat) | release (txn : Nat)
  | reportHeld (txn : Nat) | annualReport (year : Nat) | changeScreening (change : Change)
  | deleteRecord (record : Nat) | review (year : Nat)
  deriving Repr, DecidableEq

inductive Asset | orderAddress (order : Nat) | treasury | overflow | holdingWallet | operatingWallet
  | trustUSD | agentCompanyUSD | gas deriving Repr, DecidableEq
inductive Owner | entity (e : Entity) | trust deriving Repr, DecidableEq

evidence_vocabulary Q withIssuer Issuer where
  | cryptoHoldings (id : Nat) fields [usdCents] returns (.quantity .cents) issuedBy .office citing "VIII"
  | cashHoldings (id : Nat) fields [usdCents] returns (.quantity .cents) issuedBy .bank citing "VIII"
  | instrument (i : Instrument) fields [executedText] returns .truth issuedBy (.custodian i) citing "I"
  | handover fields [signedTransferDelivered] returns .truth issuedBy (.custodian (.agreement .holding .current)) citing "I"
  | signature (c : Principal) (m : Motion c) fields [officeSignedRecord] returns .truth issuedBy .office citing "II"
  | decision (c : Principal) (m : Motion c) fields [directorResolved] returns .truth issuedBy .director citing "II"
  | hiredManager (c : Principal) (manager : String) fields [retained] returns .truth issuedBy .office citing "II"
  | succession (c : Principal) (outgoing : String) fields [successorConfigured] returns .truth issuedBy .office citing "2.4"
  | approval (change : Change) fields [signedApproval] returns .truth issuedBy .agentCompany citing "IV"
  | publication (change : Change) fields [publishedAt] returns (.quantity .minutes) issuedBy .office citing "IV"
  | attestation (key measurement : String) fields [boundToInstance] returns .truth issuedBy .verifier citing "X"
  | preservation (migration : String) fields [articlePreserved] returns .truth issuedBy .verifier citing "X"
  | members (c : Principal) fields [entitiesOnly] returns .truth issuedBy .memberRegister citing "I"
  | incumbency (person : String) fields [agentCompanyManager] returns .truth issuedBy .managerRegister citing "V"
  | publicAct (id : Nat) (c : Entity) fields [decreeEntered, cancellationEntered] returns .truth issuedBy (.custodian (.externalOrder id)) citing "IX"
  | order (id : Nat) (receiver : String) fields [haltAndDeliver, release] returns .truth issuedBy .court citing "VI"
  | access (id request : Nat) (receiver record : String) fields [recordRequested] returns .truth issuedBy .court citing "VI"
  | sale (id : Nat) fields [certificatePaid, printPaid, orderFailed] returns .truth issuedBy .merchant citing "VII"
  | customerData (id : Nat) fields [held] returns .truth issuedBy .merchant citing "VII"
  | deletionRequest (id : Nat) fields [received] returns .truth issuedBy .customer citing "VII"
  | calendar (c : Entity) (year : Nat) fields [annualTaxDue, agentRenewalDue] returns .truth issuedBy .agent citing "VII"
  | performance (d : Obligation) fields [performed] returns .truth issuedBy (performanceIssuer d) citing "VII"
  | screening (txn : Nat) fields [customerScreened, payeeScreened, customerListed, payeeListed, customerLocated] returns .truth issuedBy .office citing "Sanctions"
  -- Asked for one place at a time, so that a place added to the policy's list has to be checked.
  | customerPlace (txn : Nat) (place : Place) fields [customerThere] returns .truth issuedBy .office citing "Sanctions"
  -- One entity's screening counts for all three. Funds are recorded for the entity that received, holds or refunds them.
  | orderFunds (e : Entity) (txn : Nat) fields [fromListedPerson, held, refundToPayer] returns .truth issuedBy .office citing "Sanctions"
  | screeningSystem (e : Entity) fields [failed] returns .truth issuedBy .office citing "Sanctions"
  | listCopy (e : Entity) fields [refreshedAt] returns (.quantity .minutes) issuedBy .office citing "Sanctions"
  | license (txn : Nat) fields [authorizesRelease] returns .truth issuedBy .ofac citing "Sanctions"
  | sanctionsCalendar (year : Nat) fields [heldAtMidyear, reviewDue] returns .truth issuedBy .office citing "Sanctions"
  | recordTime (record : Nat) fields [recordedAt] returns (.quantity .minutes) issuedBy .office citing "Sanctions"
  | operatorKey (operator key : String) fields [registered] returns .truth issuedBy .companyRecord citing "XI"
  | signedEntry (entry key : String) fields [verified] returns .truth issuedBy .companyRecord citing "XI"
  | designation (operator : String) fields [foundingMember] returns .truth issuedBy (.custodian .designationSchedule) citing "XI"
  -- A figure of a valuation is asked for the time that valuation states.
  | valuation fields [statedAt] returns (.quantity .minutes) issuedBy .office citing "VIII"
  | cryptoIn (wallets : List Asset) (stated : Nat) fields [usdCents] returns (.quantity .cents) issuedBy .office citing "VIII"
  | cashBalance (stated : Nat) fields [usdCents] returns (.quantity .cents) issuedBy .bank citing "VIII"
  | cashIn (accounts : List Asset) (stated : Nat) fields [usdCents] returns (.quantity .cents) issuedBy .bank citing "VIII"
  | heldFunds (stated : Nat) fields [usdCents] returns (.quantity .cents) issuedBy .office citing "XI"
  | overflowPaid (stated : Nat) fields [paid] returns .truth issuedBy .bank citing "VIII"
  -- Who owns the holdings that the overflow is paid from. Unknown until the company record says so.
  | holdingsTitle fields [settled] returns .truth issuedBy .companyRecord citing "VIII"

abbrev Cond := Formula Q
abbrev Book := RecordBook Q Unit
/-- The customer is in one of the places the policy blocks. One recorded match settles it; the
answer is no only when the records rule out every blocked place. -/
def customerInBlockedPlace (txn : Nat) : Cond :=
  (Place.all.filter blocked).foldr (fun p rest => .either (.read (Q.customerPlace txn p .customerThere)) rest) (.literal false)
/-- Some entity holds the funds for an order. One recorded hold settles it; the answer is no only
when the records say that none of the three holds them. -/
def heldByAnEntity (txn : Nat) : Cond :=
  .either (.read (Q.orderFunds .holding txn .held))
    (.either (.read (Q.orderFunds .operating txn .held)) (.read (Q.orderFunds .agentCompany txn .held)))
def executed (i : Instrument) : Cond := Term.read (Q.instrument i .executedText)
def cashValuationOwners : List Owner := [.trust, .entity .operating, .entity .holding, .entity .agentCompany]

inductive ValuationExcess | forSnapshot (id : Nat) deriving DecidableEq, Repr

inductive Effect
  | exercise (who : Actor) (c : Principal) (m : Motion c)
  | actAsAgent (agent : Entity) (c : Principal) (m : Motion c)
  | useProcedure (who : Actor) (c : Principal)
  | recordPart (who : Actor) (c : Principal) (m : Motion c)
  | obtainDecision (who : Actor) (c : Principal) (m : Motion c)
  | memberWriting (c : Principal) (m : Motion c)
  | assignSuccessor (who : Actor) (c : Principal)
  | undertakeTasks (who : Actor) (c : Principal) | impairDirector (who : Actor) (c : Principal)
  | necessaryIntermediary (task : Task) | considerTask (who : Actor) (task : Task)
  | grantor (company : Principal) | effective (change : Change)
  | autonomous (company : Principal) | publicationComplete (change : Change)
  | officeKey (key measurement : String) | officeDuty (holder : Actor) (duty : OfficeDuty)
  | stop (holder : Actor) (order : Nat) (receiver : String) | preserveKeys (holder : Actor)
  | discharged (d : Obligation)
  | allocation (ein intermediary : String) (amount : ValuationExcess)
  | amendOverflow (who : Actor) | distribute (who : Actor) (snapshot : Nat)
  | approve (who : Actor) (change : Change)
  | bindAgent (who : Actor) | einParty (who : Actor) (e : Entity)
  | judicialDecree (who : Actor) (caseId : Nat) (c : Entity) | cancelCertificate (who : Actor) (caseId : Nat) (c : Entity)
  | trustAdministration (person : String) | amendTrust (settlor : Actor) | revokeTrust (settlor : Actor)
  | trustPayment (trustee : String) (payee : Entity) (payment : Nat)
  | deliver (holder : Actor) (order : Nat) (receiver : String) | release (authority : Actor) (order : Nat) (receiver : String)
  | disclose (holder : Actor) (order request : Nat) (receiver record : String)
  | perform (debtor : Entity) (d : Obligation)
  | sanctions (who : Actor) (act : SanctionsAct)
  | followPolicy (who : Actor) | superior (clause : String) | superiorDefinition (term : String) | superiorText (document : String) | founderWriting (entry : String)
  | pay (who : Actor) (ein : String) | amend (who : Actor) (clause : String)
  deriving Repr, DecidableEq
abbrev Norm := Rule Q Effect

proviso_vocabulary Q Effect Owner
end Charter
