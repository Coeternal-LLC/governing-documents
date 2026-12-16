import Charter
import Charter.FirstSurface
import Charter.ExampleEvidence

/-! Checks on the charter in Charter.lean, including its agreement with the first encoding. -/
namespace Charter.ProvisoChecks
open Legislation Legislation.Proviso Charter.Fixtures

def wallets : List Asset := [.operatingWallet, .holdingWallet]

/-- A valuation stated at `minute`, with its figures. Amounts are in cents.
`paid` is the bank's report on whether that valuation's excess has been paid. -/
def valuation (minute crypto cash held : Nat) (paid : Option Bool := some false) : List (Entry Q Unit) := [
  observationAt minute (.valuation .statedAt) minute "office valuation statement",
  observationAt minute (.cryptoIn wallets minute .usdCents) crypto "office crypto valuation",
  observationAt minute (.cashIn [.trustUSD] minute .usdCents) cash "bank statement",
  observationAt minute (.heldFunds minute .usdCents) held "office held-funds report",
  -- The as-written reading further down still asks for one undivided cash figure.
  observationAt minute (.cashBalance minute .usdCents) cash "bank statement"] ++
  (paid.map (fun p => observationAt minute (.overflowPaid minute .paid) p "bank payment report")).toList

def combined := Charter.Vocab.term.«Combined holdings»
def excess := Charter.Vocab.term.excess
def payout := Charter.Clauses.«Charitable overflow».s3
def entrenchment := Charter.Clauses.«Charitable overflow».s4

-- $200,000 of crypto and $60,000 of cash, nothing held: $10,000 over the threshold.
/-- The company record says whether title to the holdings is settled. -/
def title (settled : Bool) : Entry Q Unit := observationAt 5 (.holdingsTitle .settled) settled "company record"
def plain := records (title true :: valuation 10 20000000 6000000 0)
#guard combined.eval plain (viewAt 20) == some 26000000
#guard excess.eval plain (viewAt 20) == some 1000000

-- Held funds are deducted before the threshold is tested.
#guard excess.eval (records (valuation 10 20000000 6000000 2000000)) (viewAt 20) == some 0

-- A second valuation that restates only crypto does not borrow the first one's cash.
def cryptoOnly := [observationAt 70 (.valuation .statedAt) 70 "second statement",
  observationAt 70 (.cryptoIn wallets 70 .usdCents) 90000000 "crypto at 70"]
#guard excess.eval (records (cryptoOnly ++ valuation 10 20000000 6000000 0)) (viewAt 80) == none

-- A complete second valuation replaces the first.
#guard excess.eval (records (valuation 70 90000000 6000000 0 ++ valuation 10 20000000 6000000 0)) (viewAt 80) == some 71000000

-- A figure recorded after the statement still counts, because it is recorded for that valuation.
def lateFigure := records [observationAt 10 (.valuation .statedAt) 10 "statement",
  observationAt 12 (.cryptoIn wallets 10 .usdCents) 26000000 "crypto, recorded two minutes later",
  observationAt 10 (.cashIn [.trustUSD] 10 .usdCents) 0 "cash", observationAt 10 (.heldFunds 10 .usdCents) 0 "held"]
#guard excess.eval lateFigure (viewAt 11) == none
#guard excess.eval lateFigure (viewAt 20) == some 1000000

-- A statement dated in the future, and a missing figure, settle nothing.
#guard excess.eval (records (valuation 50 20000000 6000000 0)) (viewAt 20) == none
#guard excess.eval (records ((valuation 10 20000000 6000000 0).take 3)) (viewAt 20) == none

-- A crypto figure for a different set of wallets does not answer the question.
#guard excess.eval (records ([observationAt 10 (.valuation .statedAt) 10 "statement",
  observationAt 10 (.cryptoIn [.operatingWallet] 10 .usdCents) 26000000 "one wallet only",
  observationAt 10 (.cashIn [.trustUSD] 10 .usdCents) 0 "cash", observationAt 10 (.heldFunds 10 .usdCents) 0 "held"])) (viewAt 20) == none

-- The duty to pay: over the threshold and not yet paid.
#guard payout.force == .must
#guard payout.consequence == Effect.pay .office "27-1661997"
#guard payout.condition.eval plain (viewAt 20) == some true
#guard payout.amount.map (·.eval plain (viewAt 20)) == some (some 1000000)
-- Once the bank reports the payment, the duty is gone until the next valuation.
def paidUp := records (title true :: observationAt 15 (.overflowPaid 10 .paid) true "bank payment report" :: valuation 10 20000000 6000000 0)
#guard payout.condition.eval paidUp (viewAt 20) == some false
#guard payout.condition.eval (records (title true :: valuation 70 90000000 6000000 0 ++ [observationAt 15 (.overflowPaid 10 .paid) true "paid"] ++ valuation 10 20000000 6000000 0)) (viewAt 80) == some true
-- Below the threshold there is no duty. With no payment report at all, nothing is established.
#guard payout.condition.eval (records (title true :: valuation 10 10000000 0 0)) (viewAt 20) == some false
#guard payout.condition.eval (records (title true :: valuation 10 20000000 6000000 0 none)) (viewAt 20) == none

-- Entrenchment names the clause by its title, so renumbering does not change it.
#guard entrenchment.force == .mustNot
#guard entrenchment.consequence == Effect.amend .memberProcedure "Charitable overflow"
#guard entrenchment.citation == "8.2"
-- The lock also covers what 8.2 is computed from.
def lockedValuation := Charter.Clauses.«Charitable overflow».s5
def lockedHeldFunds := Charter.Clauses.«Charitable overflow».s6
#guard lockedValuation.consequence == Effect.amend .memberProcedure "Valuation" && lockedValuation.force == .mustNot
#guard lockedHeldFunds.consequence == Effect.amend .memberProcedure "held funds" && lockedHeldFunds.force == .mustNot

-- The excess is due only once title to the holdings is settled. With no record of title, nothing is established.
#guard payout.condition.eval (records (title false :: valuation 10 20000000 6000000 0)) (viewAt 20) == some false
#guard payout.condition.eval (records (valuation 10 20000000 6000000 0)) (viewAt 20) == none

-- With nothing held, the amount agrees with the first surface's overflow.
def firstSurface := records [observation (.cryptoHoldings 8 .usdCents) 20000000 "office valuation",
  observation (.cashHoldings 8 .usdCents) 6000000 "bank statement"]
#guard (overflowCents 8).eval firstSurface view == excess.eval plain (viewAt 20)

-- Ownership declarations.
#guard Charter.Vocab.owner.«operating wallet».owner == .known (Owner.entity .operating)
#guard Charter.Vocab.owner.«proceeds of its sales».owner == .known (Owner.entity .operating)
#guard Charter.Vocab.owner.«order addresses».owner == .known (Owner.entity .operating)
#guard Charter.Vocab.owner.«administrative dollar account».owner == .known (Owner.entity .agentCompany)
#guard Charter.Vocab.owner.«office treasury».owner == .undecided
#guard Charter.Vocab.owner.«overflow wallet».owner == .undecided
#guard Charter.Vocab.owner.«gas reserve».owner == .undecided

-- The sentences carried over from the first surface compile to the same rules.
#guard Charter.Clauses.«Private records».s1.force == Charter.preserveKeys.force && Charter.Clauses.«Private records».s1.consequence == Charter.preserveKeys.consequence
#guard Charter.Clauses.Isolation.s1.force == Charter.guardKeys.force && Charter.Clauses.Isolation.s1.consequence == Charter.guardKeys.consequence
#guard Charter.Clauses.Isolation.s2.consequence == Charter.guardCode.consequence
#guard Charter.Clauses.Records.s1.consequence == Charter.recordActions.consequence
#guard Charter.Clauses.Records.s2.consequence == Charter.encryptPrivate.consequence
#guard Charter.Clauses.Certification.s1.consequence == Charter.certifyCalls.consequence
#guard Charter.Clauses.«Representation of the Administrative Agent».s1.force == .empowered
#guard Charter.Clauses.«Representation of the Administrative Agent».s1.consequence == Charter.bindAgent.consequence
def bothEntities := records [observation (.members .holding .entitiesOnly) true "register", observation (.members .operating .entitiesOnly) true "register"]
#guard Charter.Clauses.Isolation.s1.condition.eval bothEntities view == Charter.guardKeys.condition.eval bothEntities view
#guard Charter.Clauses.Isolation.s1.condition.eval bothEntities view == some true
#guard Charter.Clauses.Isolation.s1.condition.eval (records []) view == Charter.guardKeys.condition.eval (records []) view

/-- A per-decision certificate over the new terms, checked by the kernel. -/
theorem dutyEstablished : Established plain (viewAt 20) payout.condition := by
  unfold Established; decide +kernel
end Charter.ProvisoChecks

/-! The original text of Article VIII, kept, with what is compiled in its place. -/
namespace Charter.AsWritten
open Legislation Legislation.Proviso

party "the office" := Actor.office, Issuer.office
party "the bank" := Issuer.bank
party "the member" := Actor.memberProcedure
party "the Operating Company" := Owner.entity .operating
party "the Holding Company" := Owner.entity .holding
act "pay" := pay
act "amend" := amend
asset "the operating wallet" := Asset.operatingWallet
asset "the holding wallet" := Asset.holdingWallet
statement "valuation" := valuation
quantity "the value of the crypto in" per valuation := cryptoIn
quantity "the cash balance" per valuation := cashBalance
quantity "the total of funds for held orders" per valuation := heldFunds
condition "the excess has been paid" per valuation := overflowPaid

article VIII "Property and distributions"

  clause 8.1 "Title to assets"
    "The Operating Company is the recorded owner of each order address and the operating wallet."
      read as "The Operating Company owns the operating wallet."
    "The Holding Company is the recorded owner of the holding wallet."
      read as "The Holding Company owns the holding wallet."
    "The Administrative Agent is the recorded owner of the administrative dollar account."
      read as nothing
    "The trust is the recorded owner of the trust account."
      read as nothing
    "No owner is recorded for the office treasury, the overflow wallet and the gas reserve."
      read as nothing

  clause 8.2 "Charitable overflow"
    "The distribution threshold is two hundred fifty thousand dollars."
      read as "“The distribution threshold” means $250,000."
    added "“Held funds” means the total of funds for held orders reported by the office."
    "The combined value of the holdings is the value of crypto as determined by the office plus the cash balance reported by the bank."
      read as "“The value of crypto” means the value of the crypto in the operating wallet and the holding wallet.",
              "“Valuation” means a statement by the office, as of one time and in US dollars, of the value of crypto, the cash balance reported by the bank, and held funds.",
              "“Combined holdings” means, at the most recent valuation, the value of crypto plus the cash balance, less held funds."
    "If combined holdings exceed the distribution threshold, the excess is payable to GiveDirectly through Endaoment."
      read as "“The excess” means combined holdings minus the distribution threshold.",
              "If combined holdings exceed the distribution threshold, the office must pay the excess to GiveDirectly (EIN 27-1661997) unless, at the most recent valuation, the excess has been paid."
    "The member must not amend the charitable overflow rule."
      read as "The member must not amend this clause."

  clause 8.3 "Distribution"
    "The office may distribute the excess only when combined holdings exceed the distribution threshold and title to those holdings has been settled."
      read as nothing

end VIII
compile_document

-- The substitutes give the same result as the strict article.
open Charter.Fixtures Charter.ProvisoChecks in
#guard Vocab.term.excess.eval plain (viewAt 20) == some 1000000
open Charter.Fixtures Charter.ProvisoChecks in
#guard Clauses.«Charitable overflow».s7.condition.eval plain (viewAt 20) == some true
#guard Clauses.«Charitable overflow».s8.consequence == Effect.amend .memberProcedure "Charitable overflow"
end Charter.AsWritten

/-! What the compiler refuses. -/
namespace Charter.Refused
open Legislation Legislation.Proviso

party "the office" := Actor.office, Issuer.office
party "the bank" := Issuer.bank
party "the member" := Actor.memberProcedure
party "the Operating Company" := Owner.entity .operating
act "pay" := pay
act "amend" := amend
asset "the gas reserve" := Asset.gas
asset "the overflow wallet" := Asset.overflow
statement "valuation" := valuation
quantity "the cash balance" per valuation := cashBalance
sorry owner "the overflow wallet"

article R "Refusals" mode strict
  rejects "strict mode" in
    "The threshold is two hundred fifty thousand dollars." read as "“The threshold” means $250,000."
  rejects "strict mode" in
    added "“The threshold” means $250,000."
end R

article S "Sentences"
  clause 1.1 "Definitions"
    "“Valuation” means a statement by the office, as of one time and in US dollars, of the cash balance reported by the bank."
    "“Cash” means, at the most recent valuation, the cash balance."
    "“Floor” means $100."
    "“Misreported cash” means, at the most recent valuation, the cash balance reported by the office."
    "“Net worth” means cash minus the debts."
    "“Tangle” means cash plus floor minus $1."
    "“Floor” means $5."
    "“Early” means late amount plus $1."
    "“Misplaced” means late amount (defined in Article R) plus $1."
    "“Late amount” means $2."
    "“Ping” means pong (defined in clause 1.1) plus $1."
    "“Pong” means ping plus $1."
    "“Cents” means $2.50."
    "“Either way” means cash exceeds floor and floor exceeds cash or cash exceeds floor."
  clause 1.2 "Rules"
    "The office must pay the cash balance to Somebody (EIN 12-3456789)."
    "The office must pay cash to Somebody."
    "The office must pay cash to Somebody (EIN 12-34567)."
    "The office must dance."
    "The bank must pay cash to Somebody (EIN 12-3456789)."
    "The member may amend this clause only when cash exceeds floor."
    "The threshold is two hundred fifty thousand dollars."
    "No period"
end S

rejects "is not the declared issuer", "unknown term at “the debts”", "are mixed", "“Floor” is already defined",
    "is used before it is defined", "is defined in clause 1.1, not in Article R", "defined in terms of itself",
    "whole-dollar amount", "“and” and “or” are mixed", "this is an amount of a valuation",
    "identify the payee", "an EIN has the form", "no declared act begins “dance”", "is not declared in the role",
    "limits a permission that no sentence grants", "sentence form not recognized", "expected a final period",
    "“gas reserve” has no owner" in
  compile_document
end Charter.Refused

/-! Scope, `sorry`, and ownership as a condition. -/
namespace Charter.Scoped
open Legislation Legislation.Proviso Charter.Fixtures

party "the office" := Actor.office
party "the Operating Company" := Owner.entity .operating
party "the Holding Company" := Owner.entity .holding
act "pay" := pay
asset "the operating wallet" := Asset.operatingWallet
asset "the overflow wallet" := Asset.overflow
sorry owner "the overflow wallet"
sorry "the reserve target" : Term Q (.quantity .cents)

"“Fee” means $5."
"The Operating Company owns the operating wallet."

article A "Narrower"
  "For purposes of this article, “fee” means $7."
  "“Inside” means fee plus $1."
  clause 2.1 "Narrowest"
    "For purposes of this clause, “fee” means $9."
    "“Innermost” means fee plus $1."
end A

"“Outside” means fee plus $1."
"“Padded” means the reserve target plus fee."
"If the Operating Company owns the operating wallet, the office must pay fee to Somebody (EIN 12-3456789)."
"If the Holding Company owns the operating wallet, the office must pay fee to Somebody (EIN 12-3456789)."
"If the Operating Company owns the overflow wallet, the office must pay padded to Somebody (EIN 12-3456789)."
compile_document

#guard Vocab.term.Outside.eval (records []) view == some 600
#guard Vocab.term.Inside.eval (records []) view == some 800
#guard Vocab.term.Innermost.eval (records []) view == some 1000
#guard Vocab.term.Padded.eval (records []) view == none
#guard Clauses.«the document».s5.condition.eval (records []) view == some true
#guard Clauses.«the document».s6.condition.eval (records []) view == some false
#guard Clauses.«the document».s7.condition.eval (records []) view == none
end Charter.Scoped

/-! Article I, read through its substitutes, against the first surface's encoding. -/
namespace Charter.ArticleOneChecks
open Legislation Charter.Fixtures
open Charter.Clauses

def same (a b : Norm) : Bool := a.force == b.force && a.consequence == b.consequence

def agreements := records [observation (.instrument (.agreement .holding .current) .executedText) true "agreement",
  observation (.instrument (.agreement .operating .launch) .executedText) true "launch agreement",
  observation (.handover .signedTransferDelivered) true "transfer"]

-- 1.1: the three powers, for each company and each motion number.
#guard [Principal.holding, .operating].all fun c =>
  same («Current members».s3 c 7) (currentBind c 7) && same («Current members».s4 c 7) (currentAmend c 7) &&
  same («Current members».s5 c 7) (currentDissolve c 7) &&
  («Current members».s3 c 7).condition.eval agreements view == (currentBind c 7).condition.eval agreements view
#guard («Current members».s3 .holding 7).condition.eval agreements view == some true
#guard («Current members».s3 .operating 7).condition.eval agreements view == none
#guard same («Current members».s6 7) (currentTransfer 7)
#guard («Current members».s6 7).condition.eval agreements view == (currentTransfer 7).condition.eval agreements view

-- 1.2
#guard [Principal.holding, .operating].all fun c =>
  same (Handover.s1 c) (handoverProcedure c) &&
  (Handover.s1 c).condition.eval agreements view == (handoverProcedure c).condition.eval agreements view
#guard (Handover.s1 .operating).condition.eval agreements view == some true

-- 1.3
def bind : Motion .operating := ⟨3, .bind⟩
#guard same («Joint resolutions».s1 .operating bind) (jointDecision .operating bind)
def resolved := records [observation (.decision .operating bind .directorResolved) true "resolution"]
#guard («Joint resolutions».s1 .operating bind).condition.eval resolved view == (jointDecision .operating bind).condition.eval resolved view
#guard («Joint resolutions».s1 .operating bind).condition.eval resolved view == some true

def members (a b : Bool) := records [observation (.members .holding .entitiesOnly) a "register", observation (.members .operating .entitiesOnly) b "register"]
-- 1.4
#guard [Principal.holding, .operating].all fun c => same (Autonomy.s1 c) (autonomyStatus c) &&
  (Autonomy.s1 c).condition.eval (members true false) view == (autonomyStatus c).condition.eval (members true false) view
#guard [(true, true), (true, false), (false, true)].all fun (a, b) =>
  Charter.Vocab.term.«Autonomy has been attained».eval (members a b) view == autonomous.eval (members a b) view
#guard Charter.Vocab.term.«Autonomy has been attained».eval (records []) view == autonomous.eval (records []) view
end Charter.ArticleOneChecks

/-! Articles II to XI against the first surface's encoding: same force, same consequence, and
the same answer on an empty record. -/
namespace Charter.RestChecks
open Legislation Charter.Fixtures
open Charter.Clauses

def same (a b : Norm) : Bool :=
  a.force == b.force && a.consequence == b.consequence && a.condition.eval (records []) view == b.condition.eval (records []) view

def c : Principal := .operating
def m : Motion c := ⟨3, .amendAgreement⟩
def alice : Manager := ⟨"alice"⟩
def signing : AssessedTask := ⟨.signCode, false, false, false⟩
def req : TaskRequirements := ⟨false, false, false⟩
def receiver : NamedReceiver := ⟨4, "receiver"⟩

#guard same («Reserved business».s7 c m) (directorProcedure c m)
#guard same («Decisions and signatures».s1 c m) (decisionWriting c m)
#guard same («Ordinary business».s1 alice c 5) (managerBinds c "alice" 5)
#guard same (Replacement.s1 alice c) (replacement c "alice")
#guard same (Replacement.s2 alice c) (suspendAssignments c "alice")
#guard same («Limits of authority».s1 c m alice) (managerReserved c "alice" m)
#guard same («Limits of authority».s2 alice c) (managerControl c "alice")
#guard same (Necessity.s1 signing) (necessaryIntermediary .signCode req)
#guard same (Necessity.s2 signing c 5) (delegationLimit c .signCode 5 req)
#guard same («Agency instruments».s1 c) (companyAgency c)
#guard same («Approving authority».s1 (.code "x")) (approveChange (.code "x"))
#guard same («Publication period».s1 (.code "x")) (fullPublication (.code "x"))
#guard same («Publication period».s2 (.code "x")) (foundingPublication (.code "x"))
#guard same («Effect of a change».s1 (.code "x")) (effectiveChange (.code "x"))
#guard same («Effect of a change».s1 (.provider "x")) (effectiveChange (.provider "x"))
#guard same («Trustee succession».s3 "pat") (trustee "pat")
#guard same («Conflicted payments».s1 9 "pat") (instrumentPayment "pat" 9)
#guard same («Release of assets».s1 receiver) (release 4 "receiver")
#guard same («Private records».s2 receiver 2 "ledger") (privateRecord 4 2 "receiver" "ledger")
#guard same («Customer obligations».s1 ⟨7⟩) (certificateDuty 7)
#guard same («Customer obligations».s2 ⟨7⟩) (printDuty 7)
#guard same («Customer obligations».s3 7) (refundDuty 7)
#guard same («Customer obligations».s4 7) (privacyDuty 7)
#guard same («Customer obligations».s5 7) (deletionDuty 7)
#guard same («Annual obligations».s1 .operating 2027) (annualTaxDuty .operating 2027)
#guard same («Annual obligations».s2 .operating 2027) (renewalDuty .operating 2027)
#guard same (Discharge.s1 (.refund 7)) (discharge (.refund 7))
#guard same («Federal designations».s1 .holding) (einParty .holding)
#guard same («Public acts».s1 3 .holding) (judicialDecree 3 .holding)
#guard same («Public acts».s2 3 .holding) (cancellation 3 .holding)
#guard same («Office keys».s1 "k" ⟨"d"⟩) (officeKey "k" "d")
#guard same («Compliance policy».s1 c) (followPolicy c)
#guard same («Compliance policy».s2 "2.4") (policySuperior "2.4")
#guard same («Compliance policy».s3 "company") (definitionPrecedence "company")
#guard same «Governing text».s2 englishGoverns
#guard same («Signed entries».s1 "rachel" "entry" "key") (signedEntry "rachel" "key" "entry")

-- With the evidence each clause asks for on record, both encodings are satisfied; remove one fact and both fail.
def bothHold (a b : Norm) (book : Book) (want : Option Bool) : Bool :=
  a.condition.eval book view == want && b.condition.eval book view == want

def launch : List (Entry Q Unit) := [observation (.instrument (.agreement c .launch) .executedText) true "x",
  observation (.handover .signedTransferDelivered) true "x", observation (.instrument .directorCharter .executedText) true "x"]
#guard bothHold («Reserved business».s7 c m) (directorProcedure c m) (records launch) (some true)
#guard bothHold («Ordinary business».s1 alice c 5) (managerBinds c "alice" 5)
  (records (observation (.hiredManager c "alice" .retained) true "x" :: launch)) (some true)
#guard bothHold («Ordinary business».s1 alice c 5) (managerBinds c "alice" 5)
  (records (observation (.hiredManager c "alice" .retained) false "x" :: launch)) (some false)
#guard bothHold (Replacement.s2 alice c) (suspendAssignments c "alice")
  (records [observation (.hiredManager c "alice" .retained) false "x", observation (.succession c "alice" .successorConfigured) false "x"]) (some true)
#guard bothHold (Replacement.s2 alice c) (suspendAssignments c "alice")
  (records [observation (.hiredManager c "alice" .retained) false "x", observation (.succession c "alice" .successorConfigured) true "x"]) (some false)
def halted : List (Entry Q Unit) := [observation (.instrument .haltProtocol .executedText) true "x", observation (.order 4 "receiver" .haltAndDeliver) true "x"]
#guard bothHold («Release of assets».s1 receiver) (release 4 "receiver") (records (observation (.order 4 "receiver" .release) true "x" :: halted)) (some true)
#guard bothHold («Private records».s2 receiver 2 "ledger") (privateRecord 4 2 "receiver" "ledger")
  (records (observation (.access 4 2 "receiver" "ledger" .recordRequested) true "x" :: halted)) (some true)
#guard bothHold («Public acts».s1 3 .holding) (judicialDecree 3 .holding) (records [observation (.publicAct 3 .holding .decreeEntered) true "x"]) (some true)
#guard bothHold («Public acts».s2 3 .holding) (cancellation 3 .holding) (records [observation (.publicAct 3 .holding .cancellationEntered) true "x"]) (some true)
def approved (change : Change) : List (Entry Q Unit) := launch ++ [observation (.approval change .signedApproval) true "x",
  observationAt 0 (.publication change .publishedAt) 0 "x",
  observation (.members .holding .entitiesOnly) true "x", observation (.members .operating .entitiesOnly) true "x"]
#guard bothHold («Effect of a change».s1 (.code "x")) (effectiveChange (.code "x")) (records (approved (.code "x"))) ((effectiveChange (.code "x")).condition.eval (records (approved (.code "x"))) view)
#guard bothHold («Effect of a change».s1 (.provider "x")) (effectiveChange (.provider "x")) (records (approved (.provider "x"))) ((effectiveChange (.provider "x")).condition.eval (records (approved (.provider "x"))) view)
#guard bothHold («Effect of a change».s1 (.provider "x")) (effectiveChange (.provider "x"))
  (records (observation (.preservation "x" .articlePreserved) true "x" :: approved (.provider "x")))
  ((effectiveChange (.provider "x")).condition.eval (records (observation (.preservation "x" .articlePreserved) true "x" :: approved (.provider "x"))) view)
#guard bothHold («Signed entries».s1 "rachel" "entry" "key") (signedEntry "rachel" "key" "entry")
  (records [observation (.designation "rachel" .foundingMember) true "x", observation (.operatorKey "rachel" "key" .registered) true "x", observation (.signedEntry "entry" "key" .verified) true "x"]) (some true)
#guard bothHold («Office keys».s1 "k" ⟨"d"⟩) (officeKey "k" "d")
  (records (observation (.attestation "k" "d" .boundToInstance) true "x" :: approved (.code "d")))
  ((officeKey "k" "d").condition.eval (records (observation (.attestation "k" "d" .boundToInstance) true "x" :: approved (.code "d"))) view)
end Charter.RestChecks

/-! What “a” means is settled by the sentence, or left open. -/
namespace Charter.Readings
open Legislation Legislation.Proviso Charter.Fixtures

party "the member" := Actor.memberProcedure
category "task" := Task
category "manager" := String
act "consider _" := fun (who : Actor) (t : Task) => Effect.considerTask who t
condition "_ is urgent" := fun (t : Task) => (Term.literal (t == .service) : Cond)
condition "_ is retained" := fun (m : String) => Term.read (Q.hiredManager .operating m .retained)

-- Settled: the task is what a prohibition covers, and the manager sits in an “if” clause.
"The member must not consider a task if a manager is retained."
-- Open: “unless a manager is retained” may mean some manager or every manager.
"The member must not consider a task unless a manager is retained."
-- Open: a duty to consider “a task” may be a duty for one task or for each.
"The member must consider a task if a manager is retained."
-- Settled by the words.
"The member must consider every task unless every manager is retained."
-- Settled: the task is mentioned again in another clause.
"The member must consider a task if that task is urgent."
compile_document

def retained (v : Bool) := records [observation (.hiredManager .operating "alice" .retained) v "register"]
#guard (Clauses.«the document».s1 .service "alice").condition.eval (retained true) view == some true
#guard (Clauses.«the document».s2 .service "alice").condition.eval (retained false) view == none
#guard (Clauses.«the document».s2 .service "alice").condition.eval (retained true) view == some false
#guard (Clauses.«the document».s3 .service "alice").condition.eval (retained true) view == none
#guard (Clauses.«the document».s4 .service "alice").condition.eval (retained false) view == some true
#guard (Clauses.«the document».s5 .service).condition.eval (retained false) view == some true
end Charter.Readings

/-! Sentences that have no counterpart in the first surface. -/
namespace Charter.NewSentenceChecks
open Legislation Charter.Fixtures
open Charter.Clauses

def c : Principal := .operating
def delegation : Motion c := ⟨8, .delegate .signCode⟩
def other : Motion c := ⟨9, .amendAgreement⟩
def needsHuman : AssessedTask := ⟨.signCode, false, false, false⟩
def needsNoHuman : AssessedTask := ⟨.signCode, false, false, true⟩
def granted : List (Entry Q Unit) := [observation (.instrument .agency .executedText) true "x",
  observation (.decision c delegation .directorResolved) true "x", observation (.signature c delegation .officeSignedRecord) true "x",
  observation (.decision c other .directorResolved) true "x", observation (.signature c other .officeSignedRecord) true "x"]

-- 3.3: the Administrative Agent may perform a task only under a resolved, signed motion that delegates it,
-- for a company that has granted its agency, and only a task that needs a human.
#guard («Individual delegations».s1 needsHuman c delegation).force == .empowered
#guard («Individual delegations».s1 needsHuman c delegation).consequence == Effect.actAsAgent .agentCompany c delegation
#guard («Individual delegations».s1 needsHuman c delegation).condition.eval (records granted) view == some true
#guard («Individual delegations».s1 needsHuman c other).condition.eval (records granted) view == some false
#guard («Individual delegations».s1 needsNoHuman c delegation).condition.eval (records granted) view == some false
#guard («Individual delegations».s1 needsHuman c delegation).condition.eval (records (granted.drop 1)) view == none

-- The two office duties restored from the 8 December draft.
#guard «Decisions and signatures».s2.force == .must && «Decisions and signatures».s2.consequence == Effect.officeDuty .office .signDecisions
#guard «Limits of authority».s3.force == .must && «Limits of authority».s3.consequence == Effect.officeDuty .office .keepRegister

-- The editions, stated in terms of the launch agreement.
def launched := records [observation (.instrument (.agreement c .launch) .executedText) true "x", observation (.handover .signedTransferDelivered) true "x"]
def notLaunched := records [observation (.instrument (.agreement c .launch) .executedText) false "x", observation (.handover .signedTransferDelivered) true "x"]
#guard (Charter.Vocab.when.«launch edition governs _».c0 c).eval launched view == some true
#guard (Charter.Vocab.when.«current edition governs _».c1 c).eval launched view == some false
#guard (Charter.Vocab.when.«current edition governs _».c1 c).eval notLaunched view == some true

-- 6.3: disclosure is limited to the receiver and the record the request names.
def r : NamedReceiver := ⟨4, "receiver"⟩
#guard («Private records».s3 r "ledger" 2).required.eval (records [observation (.instrument .haltProtocol .executedText) true "x",
  observation (.order 4 "receiver" .haltAndDeliver) true "x", observation (.access 4 2 "receiver" "ledger" .recordRequested) true "x"]) view == some true
#guard («Private records».s3 r "ledger" 2).required.eval (records [observation (.instrument .haltProtocol .executedText) true "x",
  observation (.order 4 "receiver" .haltAndDeliver) true "x", observation (.access 4 2 "receiver" "ledger" .recordRequested) false "x"]) view == some false
end Charter.NewSentenceChecks

/-! Lists, limits read into the permissions they limit, “only” and “alone”, a power used as a
condition, a number read from the text, and a defined role. -/
namespace Charter.ListChecks
open Legislation Charter.Fixtures Charter.RestChecks
open Charter.Clauses

def attained : List (Entry Q Unit) := launch ++ [observation (.members .holding .entitiesOnly) true "x",
  observation (.members .operating .entitiesOnly) true "x"]
def preserved (value : Bool) : List (Entry Q Unit) := observation (.preservation "x" .articlePreserved) value "x" :: attained

-- 4.1: the limit stated for migrations is part of the power to approve any change, and touches only migrations.
#guard («Approving authority».s1 (.code "x")).condition.eval (records attained) view == some true
#guard («Approving authority».s1 (.provider "x")).condition.eval (records attained) view == none
#guard («Approving authority».s1 (.provider "x")).condition.eval (records (preserved false)) view == some false
#guard («Approving authority».s1 (.provider "x")).condition.eval (records (preserved true)) view == some true

-- 4.3 refers to that power, so a migration that fails the limit does not take effect.
#guard («Effect of a change».s1 (.provider "x")).condition.eval (records (approved (.provider "x") ++ [observation (.preservation "x" .articlePreserved) false "x"])) view == some false

-- 4.1 “alone”: the act is beyond everyone else's power.
#guard («Approving authority».s1.others (.code "x") Actor.office).force == .unable
#guard («Approving authority».s1.others (.code "x") Actor.office).consequence == Effect.approve .office (.code "x")
#guard («Approving authority».s1.others (.code "x") Actor.office).condition.eval (records attained) view == some true
#guard («Approving authority».s1.others (.code "x") Actor.agentCompany).condition.eval (records attained) view == some false

-- 1.1 gives the Founding Member the power and says nothing about anyone else's.
#guard («Current members».s6 7).force == .empowered
#guard («Current members».s6 7).consequence == Effect.exercise .founder .holding ⟨7, .transferInterest rfl⟩

-- 2.1 and 3.2: one fact per item of the list; the rule after the list keeps its number.
example : «Reserved business».s6 = «Reserved business».s6 := rfl
example : «Eligible tasks».s8 = «Eligible tasks».s8 := rfl
#guard («Reserved business».s7 .operating ⟨3, .amendAgreement⟩).force == .must

-- 5.2 and 5.3: “the Trustee” is each person who holds the office, and the rule takes that for granted.
def inOffice (value : Bool) := records [observation (.instrument .trust .executedText) true "x",
  observation (.incumbency "pat" .agentCompanyManager) value "x"]
#guard («Trustee succession».s3 "pat").force == .empowered
#guard («Trustee succession».s3 "pat").condition.eval (inOffice true) view == some true
#guard («Trustee succession».s3 "pat").condition.eval (inOffice false) view == some false
#guard («Conflicted payments».s1 9 "pat").condition.eval (inOffice false) view == some false
end Charter.ListChecks

/-! What the compiler refuses in lists, in “only”, and in a power used as a condition. -/
namespace Charter.RefusedLists
open Legislation Legislation.Proviso

party "the office" := Actor.office
party "the member" := Actor.memberProcedure
category "change" := Change
category "person" := String
act "approve _" := fun (who : Actor) (change : Change) => Effect.approve who change
condition "_ has been signed" := fun (change : Change) => Term.read (Q.approval change .signedApproval)

article L "Lists"
  clause 1.1 "Bad lists"
    "The office may approve a change if:"
    "(a) that change has been signed;"
    "(b) that change has been signed."
    "The office may approve a change unless:"
    "Only the office must approve each change."
    "The member has these duties:"
    "(a) to approve;"
    "The office may approve any change if the member may approve that change."
    "The office may approve a change only when the Auditor has power to approve that change."
    "“The Auditor” means the person who has been signed."
end L

rejects "must end “; and” or “; or”", "no lettered items follow the colon", "“only” and “alone” go with",
    "a colon introduces a list", "no sentence grants this", "is used before the sentence that defines it" in
  compile_document
end Charter.RefusedLists
