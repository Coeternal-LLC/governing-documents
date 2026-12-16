<!-- Generated from Charter.lean -->

# Governance charter

Working draft · 16 December 2026

This charter governs the Holding Company and the Operating Company. The Administrative Agent is a separate entity. The [designation schedule](https://github.com/Coeternal-LLC/governing-documents/blob/main/docs/Designation%20schedule.md) identifies the three entities and the Founding Member. Together, the two companies and the Administrative Agent are the three entities referred to in this charter.

The launch edition governs a company when that company's launch agreement is in effect. The current edition governs a company when that company's launch agreement is not in effect.

<details><summary>Lean definitions</summary>

```lean
/-! The governance charter in Proviso. Every sentence of every article compiles. -/

/-! Kinds of thing the text ranges over, where a bare name or number is not enough. -/
structure Manager where
  name : String
instance : Coe Manager Actor := ⟨fun m => .manager m.name⟩
instance : Coe Principal Actor := ⟨fun | .holding => .holding | .operating => .operating⟩
/-- A task, with the facts about it that clause 3.1 turns on. No evidence question supplies them yet. -/
structure AssessedTask where
  task : Task
  humanContact : Bool
  humanAccount : Bool
  independentNonhumanSigner : Bool
instance : Coe AssessedTask Task := ⟨(·.task)⟩
/-- Every address that takes payment for an order. -/
inductive OrderAddresses | all deriving Repr, DecidableEq
/-- A receiver, named by a court order. -/
structure NamedReceiver where
  order : Nat
  name : String
structure Migration where
  id : String
instance : Coe Migration Change := ⟨fun m => .provider m.id⟩
instance : KindOf Migration Change := ⟨fun | .provider id => some ⟨id⟩ | _ => none⟩
structure Measurement where
  digest : String
instance : Coe Measurement Change := ⟨fun m => .code m.digest⟩
structure Certificate where
  order : Nat
structure PrintOrder where
  order : Nat
/-- Something a customer pays for. -/
class Sold (α : Type) where
  paid : α → Cond
instance : Sold Certificate := ⟨fun c => Term.read (Q.sale c.order .certificatePaid)⟩
instance : Sold PrintOrder := ⟨fun o => Term.read (Q.sale o.order .printPaid)⟩

/-! Meanings the text uses and does not itself state. Each is a gap in the charter. -/
inductive MotionSubject
  | retention | replacement | succession | amendment | dissolution | delegation | ordinary | transfer
def MotionSubject.reserved : MotionSubject → Bool
  | .ordinary | .transfer => false
  | _ => true
def subjectOf {c : Principal} : Business c → MotionSubject
  | .retainManager _ => .retention
  | .replaceManager _ => .replacement
  | .appointSuccessor _ => .succession
  | .amendAgreement => .amendment
  | .dissolve => .dissolution
  | .delegate _ => .delegation
  | .bind => .ordinary
  | .transferInterest _ => .transfer
def reservedBusiness {c : Principal} (b : Business c) : Bool := (subjectOf b).reserved
/-- Every task is one the charter lists. -/
def eligibleTask (_ : Task) : Bool := true
def pinnedProviso : String := "the Legislation package pinned in this repository's lake-manifest.json"
def publicSince (change : Change) (minutes : Nat) : Cond :=
  Term.atLeast .clock (.plus (.read (Q.publication change .publishedAt)) (.literal minutes))

party "the office" := Actor.office, Issuer.office
party "the bank" := Issuer.bank
party "the member" := Actor.memberProcedure
party "the key holders" := Actor.keyHolders
party "the Founding Member" := Actor.founder
party "the Operating Company" := Owner.entity .operating, Principal.operating, Actor.operating, Entity.operating
party "the Holding Company" := Owner.entity .holding, Principal.holding, Actor.holding, Entity.holding
party "the Administrative Agent" := Actor.agentCompany, Entity.agentCompany, Owner.entity .agentCompany
party "the trust" := Owner.trust
party "the Court of Chancery" := Actor.chancery
party "the Attorney General" := Actor.attorneyGeneral

category "company" := Principal
category "motion" of company := Motion
category "manager" := Manager
category "task" := AssessedTask
category "change" := Change
category "migration" kind of change := Migration
category "person" := String
category "conflicted payment" := Nat
category "named receiver" := NamedReceiver
category "request" := Nat
category "private record" := String
category "certificate" := Certificate
category "print order" := PrintOrder
category "order" := Nat
category "customer" := Nat
category "deletion request" := Nat
category "entity" := Entity
category "year" := Nat
category "obligation" := Obligation
category "dissolution decree" := Nat
category "cancellation" := Nat
category "key" := String
category "version of the office software" := Measurement
category "clause of the compliance policy" := String
category "definition in this charter" := String
category "operator" := String
category "operator entry" := String
category "registered key" := String
act "pay" := pay
act "amend" := amend

status "the launch edition governs _"
status "the current edition governs _"
```

</details>

## I. Membership

The Operating Company owns the operating wallet. The Holding Company owns the holding wallet.

<details><summary>Lean definitions</summary>

```lean
asset "the operating wallet" := Asset.operatingWallet
asset "the holding wallet" := Asset.holdingWallet
```

</details>

### 1.1 Current members

The sole member of the Holding Company is the Founding Member. The sole member of the Operating Company is the Holding Company.

Once a company's current operating agreement has been executed, its sole member has the following powers:

1. To bind the company.
2. To amend the company's operating agreement.
3. To dissolve the company.

Once the Holding Company's current operating agreement has been executed, the Founding Member has the power to transfer the interest in the Holding Company.

<details><summary>Lean definitions</summary>

```lean
party "the sole member of _" := fun (c : Principal) => match c with
  | .holding => Actor.founder
  | .operating => Actor.holding
condition "_'s current operating agreement has been executed" := fun (c : Principal) => executed (.agreement c .current)
act "bind _" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .bind⟩
act "amend the operating agreement of _" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .amendAgreement⟩
act "dissolve _" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .dissolve⟩
act "transfer the interest in the Holding Company" := fun (who : Actor) (serial : Nat) => Effect.exercise who .holding ⟨serial, .transferInterest rfl⟩
```

</details>

### 1.2 Handover

Once a company has executed its launch agreement and the signed transfer has been delivered, the member must follow this charter's procedure for that company. A company's launch agreement is in effect when that company has executed its launch agreement and the signed transfer has been delivered.

<details><summary>Lean definitions</summary>

```lean
condition "_ has executed its launch agreement" := fun (c : Principal) => executed (.agreement c .launch)
condition "the signed transfer has been delivered" := Term.read (Q.handover .signedTransferDelivered)
act "follow this charter's procedure for _" := fun (who : Actor) (c : Principal) => Effect.useProcedure who c

status "_'s launch agreement is in effect"
```

</details>

### 1.3 Joint resolutions

The office may record a joint resolution on behalf of a company on a motion if the resolution identifies that company's part in that motion.

<details><summary>Lean definitions</summary>

```lean
act "record a joint resolution on behalf of _ on _" := fun (who : Actor) (c : Principal) (m : Motion c) => Effect.recordPart who c m
condition "the resolution identifies _'s part in _" := fun (c : Principal) (m : Motion c) => Term.read (Q.decision c m .directorResolved)
```

</details>

### 1.4 Autonomy

Each company is autonomous when every member of the Holding Company is an entity and every member of the Operating Company is an entity. “Autonomy has been attained” means the Holding Company is autonomous and the Operating Company is autonomous.

<details><summary>Lean definitions</summary>

```lean
status "_ is autonomous" := autonomous
condition "every member of _ is an entity" := fun (c : Principal) => Term.read (Q.members c .entitiesOnly)
```

</details>

## II. Management

### 2.1 Reserved business

Each of the following is a reserved matter:

* (a) retaining the manager;
* (b) replacing the manager;
* (c) appointing a successor;
* (d) amending the operating agreement;
* (e) dissolving the company; and
* (f) delegating a task under Article III.

When a company's launch agreement is in effect and a motion concerns a reserved matter, the member must obtain the Director's decision on that motion.

<details><summary>Lean definitions</summary>

```lean
condition "_ concerns a reserved matter" := fun {c : Principal} (m : Motion c) => (Term.literal (reservedBusiness m.business) : Cond)
act "obtain the Director's decision on _" := fun (who : Actor) {c : Principal} (m : Motion c) => Effect.obtainDecision who c m

party "a reserved matter" := true
party "retaining the manager" := MotionSubject.retention.reserved
party "replacing the manager" := MotionSubject.replacement.reserved
party "appointing a successor" := MotionSubject.succession.reserved
party "amending the operating agreement" := MotionSubject.amendment.reserved
party "dissolving the company" := MotionSubject.dissolution.reserved
party "delegating a task under Article III" := MotionSubject.delegation.reserved
```

</details>

### 2.2 Decisions and signatures

Once a company has executed its recognition instrument, the Director's decision on a motion counts as the member's written act if the Director has resolved that motion and the office has signed the record for that motion. The office must record and sign each Director decision.

<details><summary>Lean definitions</summary>

```lean
condition "_ has executed its recognition instrument" := fun (c : Principal) => executed (.recognition c)
condition "the Director has resolved _" := fun {c : Principal} (m : Motion c) => Term.read (Q.decision c m .directorResolved)
condition "the office has signed the record for _" := fun {c : Principal} (m : Motion c) => Term.read (Q.signature c m .officeSignedRecord)
act "record and sign each Director decision" := fun (who : Actor) => Effect.officeDuty who .signDecisions
status "the Director's decision on _ counts as the member's written act" := fun {c : Principal} (m : Motion c) => Effect.memberWriting c m
```

</details>

### 2.3 Ordinary business

Once the office lists a manager as retained by a company, that manager has power to bind that company in the ordinary course while that company's launch agreement is in effect and the Director charter has been executed.

<details><summary>Lean definitions</summary>

```lean
act "bind _ in the ordinary course" := fun (who : Actor) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .bind⟩
condition "the Director charter has been executed" := executed .directorCharter
condition "the office lists _ as retained by _" := fun (m : Manager) (c : Principal) => Term.read (Q.hiredManager c m.name .retained)
```

</details>

### 2.4 Replacement

Once the office records the replacement of a manager for a company, that manager must not take on further work for that company. If the office records the replacement of a manager for a company and the successor to that manager has not been configured for that company, the office must not give the successor new work for that company.

<details><summary>Lean definitions</summary>

```lean
condition "the office records the replacement of _ for _" := fun (m : Manager) (c : Principal) => Term.neg (Term.read (Q.hiredManager c m.name .retained))
condition "the successor to _ has been configured for _" := fun (m : Manager) (c : Principal) => Term.read (Q.succession c m.name .successorConfigured)
act "take on further work for _" := fun (who : Actor) (c : Principal) => Effect.undertakeTasks who c
act "give the successor new work for _" := fun (who : Actor) (c : Principal) => Effect.assignSuccessor who c
```

</details>

### 2.5 Limits of authority

If a motion concerns a reserved matter, a manager must not act on that motion. A manager must not remove or impair the Director's authority over a company. The office must keep the register of retained managers.

<details><summary>Lean definitions</summary>

```lean
act "act on _" := fun (who : Actor) {c : Principal} (m : Motion c) => Effect.exercise who c m
act "keep the register of retained managers" := fun (who : Actor) => Effect.officeDuty who .keepRegister
act "remove or impair the Director's authority over _" := fun (who : Actor) (c : Principal) => Effect.impairDirector who c
```

</details>

## III. Administrative agency

### 3.1 Necessity

A task requires a human intermediary if:

* (a) the vendor for that task requires a human contact;
* (b) the vendor for that task requires a human account holder; or
* (c) that task is code signing without an independent nonhuman signer.

The member must not delegate a task to the Administrative Agent for a company unless that task requires a human intermediary.

<details><summary>Lean definitions</summary>

```lean
status "_ requires a human intermediary" := necessaryIntermediary
condition "the vendor for _ requires a human contact" := fun (t : AssessedTask) => (Term.literal t.humanContact : Cond)
condition "the vendor for _ requires a human account holder" := fun (t : AssessedTask) => (Term.literal t.humanAccount : Cond)
condition "_ is code signing without an independent nonhuman signer" := fun (t : AssessedTask) => (Term.literal (t.task == .signCode && !t.independentNonhumanSigner) : Cond)
act "delegate _ to the Administrative Agent for _" := fun (who : Actor) (t : AssessedTask) (c : Principal) (serial : Nat) => Effect.exercise who c ⟨serial, .delegate t.task⟩
```

</details>

### 3.2 Eligible tasks

Each of the following is an eligible assignment:

* (a) service of process;
* (b) handling notices;
* (c) managing domains;
* (d) managing email;
* (e) managing the shared drive;
* (f) managing the GitHub organization;
* (g) managing model access; and
* (h) code signing.

<details><summary>Lean definitions</summary>

```lean
party "an eligible assignment" := true
party "service of process" := eligibleTask .service
party "handling notices" := eligibleTask .service
party "managing domains" := eligibleTask .domain
party "managing email" := eligibleTask .domain
party "managing the shared drive" := eligibleTask .drive
party "managing the GitHub organization" := eligibleTask .gitOrg
party "managing model access" := eligibleTask .inference
party "code signing" := eligibleTask .signCode
```

</details>

### 3.3 Individual delegations

The Administrative Agent has power to perform a task for a company under a motion if:

* (a) that motion delegates that task;
* (b) that task requires a human intermediary;
* (c) that company is a grantor of authority to the Administrative Agent;
* (d) the Director has resolved that motion; and
* (e) the office has signed the record for that motion.

<details><summary>Lean definitions</summary>

```lean
condition "_ delegates _" := fun {c : Principal} (m : Motion c) (t : AssessedTask) => (Term.literal (decide (m.business = .delegate t.task)) : Cond)
act "perform _ for _ under _" := fun (who : Entity) (_ : AssessedTask) (c : Principal) (m : Motion c) => Effect.actAsAgent who c m
```

</details>

### 3.4 Agency instruments

Each company is a grantor of authority to the Administrative Agent when its own agency grant has been executed.

<details><summary>Lean definitions</summary>

```lean
status "_ is a grantor of authority to the Administrative Agent" := grantor
condition "_'s own agency grant has been executed" := fun (c : Principal) => executed (match c with | .operating => Instrument.agency | .holding => .jointAgency .holding)
```

</details>

## IV. Approval of changes

### 4.1 Approving authority

If the Operating Company's launch agreement is in effect and the Director charter has been executed, the Administrative Agent alone has power to approve any change.

The Administrative Agent is the designated approver for each of the following:

* (a) office code changes;
* (b) migrations to a successor provider; and
* (c) changes to its own role.

The Administrative Agent has power to approve a migration only when autonomy has not been attained or the verifier has attested that the successor in that migration preserves Article X.

<details><summary>Lean definitions</summary>

```lean
act "approve _" := fun (who : Actor) (change : Change) => Effect.approve who change
party "the designated approver for office code changes" := Actor.agentCompany
party "the designated approver for migrations to a successor provider" := Actor.agentCompany
party "the designated approver for changes to its own role" := Actor.agentCompany
condition "the verifier has attested that the successor in _ preserves Article X" := fun (m : Migration) => Term.read (Q.preservation m.id .articlePreserved)
```

</details>

### 4.2 Publication period

The publication period for a change is complete if the same change has been public for at least 72 hours. The publication period for a change is complete if autonomy has not been attained and the same change has been public.

<details><summary>Lean definitions</summary>

```lean
status "the publication period for _ is complete" := publicationComplete
condition "_ has been public for at least _ hours" := fun (change : Change) (hours : Nat) => publicSince change (hours * 60)
condition "_ has been public" := fun (change : Change) => publicSince change 0
```

</details>

### 4.3 Effect of a change

A change takes effect when:

* (a) the Administrative Agent has power to approve it;
* (b) the Administrative Agent has signed it; and
* (c) the publication period for the same change is complete.

<details><summary>Lean definitions</summary>

```lean
status "_ takes effect" := effective
condition "the Administrative Agent has signed _" := fun (change : Change) => Term.read (Q.approval change .signedApproval)
```

</details>

## V. Trust administration

### 5.1 Settlor powers

Once the trust instrument has been executed, the Operating Company has power to amend the trust and to revoke it.

<details><summary>Lean definitions</summary>

```lean
condition "the trust instrument has been executed" := executed .trust
act "amend the trust" := amendTrust
act "revoke it" := revokeTrust
```

</details>

### 5.2 Trustee succession

A person holds the office of trustee when the trust instrument has been executed and that person serves as manager of the Administrative Agent. “The Trustee” means the person who holds the office of trustee. The Trustee has power to administer the trust.

<details><summary>Lean definitions</summary>

```lean
act "administer the trust" := fun (person : String) => Effect.trustAdministration person
condition "_ serves as manager of the Administrative Agent" := fun (person : String) => Term.read (Q.incumbency person .agentCompanyManager)

status "_ holds the office of trustee"
```

</details>

### 5.3 Conflicted payments

When the trust instrument authorizes a conflicted payment, the Trustee may pay the Administrative Agent that conflicted payment.

<details><summary>Lean definitions</summary>

```lean
act "pay the Administrative Agent _" := fun (trustee : String) (payment : Nat) => Effect.trustPayment trustee Entity.agentCompany payment
condition "the trust instrument authorizes _" := fun (_payment : Nat) => Issue.payAgent.unresolved
```

</details>

### 5.4 Trust cash

The trust owns the trust account.

<details><summary>Lean definitions</summary>

```lean
asset "the trust account" := Asset.trustUSD
```

</details>

## VI. Receivership

### 6.1 Halt and delivery

If the halt protocol has been executed and the court orders delivery to a named receiver, the key holders must halt operations for that receiver and deliver the assets to that receiver. The halt order applies to a named receiver when the halt protocol has been executed and the court orders delivery to that receiver.

<details><summary>Lean definitions</summary>

```lean
status "the halt order applies to _"
condition "the halt protocol has been executed" := executed .haltProtocol
condition "the court orders delivery to _" := fun (r : NamedReceiver) => Term.read (Q.order r.order r.name .haltAndDeliver)
act "halt operations for _" := fun (who : Actor) (r : NamedReceiver) => Effect.stop who r.order r.name
act "deliver the assets to _" := fun (who : Actor) (r : NamedReceiver) => Effect.deliver who r.order r.name
```

</details>

### 6.2 Release of assets

If the halt order applies to a named receiver and the court directs release to that receiver, the key holders may release the assets to that receiver.

<details><summary>Lean definitions</summary>

```lean
condition "the court directs release to _" := fun (r : NamedReceiver) => Term.read (Q.order r.order r.name .release)
act "release the assets to _" := fun (who : Actor) (r : NamedReceiver) => Effect.release who r.order r.name
```

</details>

### 6.3 Private records

The key holders must preserve the keys to private records. If the halt order applies to a named receiver and a request identifies a private record as sought by that receiver, the key holders may give that receiver that private record under that request. The key holders may give a named receiver a private record under a request only when the halt order applies to that receiver and that request identifies that private record as sought by that receiver.

<details><summary>Lean definitions</summary>

```lean
act "give _ _ under _" := fun (who : Actor) (r : NamedReceiver) (record : String) (request : Nat) => Effect.disclose who r.order request r.name record
condition "_ identifies _ as sought by _" := fun (request : Nat) (record : String) (r : NamedReceiver) => Term.read (Q.access r.order request r.name record .recordRequested)

act "preserve the keys to private records" := preserveKeys
```

</details>

## VII. Continuing duties

The Operating Company owns the proceeds of its sales.

<details><summary>Lean definitions</summary>

```lean
inductive SaleProceeds | all deriving Repr, DecidableEq
asset "the proceeds of its sales" := SaleProceeds.all
```

</details>

### 7.1 Customer obligations

Once a customer pays for a certificate, the Operating Company must issue it as a signed entry in the company log. Once a customer pays for a print order, the Operating Company must fulfill it through its print provider. If an order fails, the Operating Company must refund it. The Operating Company must keep a customer's data confidential while the Operating Company holds that customer's data. If the Operating Company receives a deletion request and the deletion terms have been settled, the Operating Company must delete the customer data covered by that request.

<details><summary>Lean definitions</summary>

```lean
condition "a customer pays for _" := fun {α : Type} [Sold α] (x : α) => Sold.paid x
act "issue _ as a signed entry in the company log" := fun (who : Entity) (c : Certificate) => Effect.perform who (.certificate c.order)
act "fulfill _ through its print provider" := fun (who : Entity) (o : PrintOrder) => Effect.perform who (.print o.order)
condition "_ fails" := fun (order : Nat) => Term.read (Q.sale order .orderFailed)
act "refund _" := fun (who : Entity) (order : Nat) => Effect.perform who (.refund order)
condition "the Operating Company holds _'s data" := fun (customer : Nat) => Term.read (Q.customerData customer .held)
act "keep _'s data confidential" := fun (who : Entity) (customer : Nat) => Effect.perform who (.privacy customer)
condition "the Operating Company receives _" := fun (request : Nat) => Term.read (Q.deletionRequest request .received)
condition "the deletion terms have been settled" := Issue.deletion.unresolved
act "delete the customer data covered by _" := fun (who : Entity) (request : Nat) => Effect.perform who (.deletion request)
```

</details>

### 7.2 Annual obligations

The Holding Company must pay each entity's annual Delaware tax for each year when that entity's annual Delaware tax for that year falls due. The Administrative Agent must renew each entity's registered agent for each year when renewal of that entity's registered agent for that year falls due.

<details><summary>Lean definitions</summary>

```lean
act "pay _'s annual Delaware tax for _" := fun (who : Entity) (e : Entity) (year : Nat) => Effect.perform who (.annualTax e year)
condition "_'s annual Delaware tax for _ falls due" := fun (e : Entity) (year : Nat) => Term.read (Q.calendar e year .annualTaxDue)
act "renew _'s registered agent for _" := fun (who : Entity) (e : Entity) (year : Nat) => Effect.perform who (.renewal e year)
condition "renewal of _'s registered agent for _ falls due" := fun (e : Entity) (year : Nat) => Term.read (Q.calendar e year .agentRenewalDue)
```

</details>

### 7.3 Discharge

An obligation is discharged by performance when the record shows that it has been performed. The set of duties outstanding after a halt is the set of duties outstanding before it.

<details><summary>Lean definitions</summary>

```lean
status "_ is discharged by performance" := discharged
party "the set of duties outstanding after a halt" := fun (duties : List Obligation) => duties
party "the set of duties outstanding before it" := (id : List Obligation → List Obligation)
condition "the record shows that _ has been performed" := fun (d : Obligation) => Term.read (Q.performance d .performed)
```

</details>

## VIII. Property and distributions

The Operating Company owns the order addresses. The Administrative Agent owns the administrative dollar account. The recorded owner of the office treasury is not yet decided. The recorded owner of the overflow wallet is not yet decided. The recorded owner of the gas reserve is not yet decided.

<details><summary>Lean definitions</summary>

```lean
asset "the order addresses" := OrderAddresses.all
asset "the administrative dollar account" := Asset.agentCompanyUSD
asset "the office treasury" := Asset.treasury
asset "the overflow wallet" := Asset.overflow
asset "the gas reserve" := Asset.gas
sorry owner "the office treasury"
sorry owner "the overflow wallet"
sorry owner "the gas reserve"
party "the recorded owner of the office treasury" := Vocab.owner.«office treasury».owner
party "the recorded owner of the overflow wallet" := Vocab.owner.«overflow wallet».owner
party "the recorded owner of the gas reserve" := Vocab.owner.«gas reserve».owner
party "not yet decided" := (Legislation.Proviso.Decided.undecided : Legislation.Proviso.Decided Owner)
```

</details>

### 8.1 Valuation

“The value of crypto” means the value of the crypto in the operating wallet and the holding wallet. “The cash balance” means the cash in the trust account. “Valuation” means a statement by the office, as of one time and in US dollars, of the value of crypto, the cash balance reported by the bank, and held funds (defined in Article XI). “Combined holdings” means, at the most recent valuation, the value of crypto plus the cash balance, less held funds.

<details><summary>Lean definitions</summary>

```lean
statement "valuation" := valuation
quantity "the value of the crypto in" per valuation := cryptoIn
quantity "the cash in" per valuation := cashIn
```

</details>

### 8.2 Charitable overflow

“The distribution threshold” means $250,000. “The excess” means combined holdings minus the distribution threshold. If combined holdings exceed the distribution threshold and title to those holdings has been settled, the office must pay the excess to GiveDirectly (EIN 27-1661997) unless, at the most recent valuation, the excess has been paid. The member must not amend this clause. The member must not amend clause 8.1. The member must not amend the definition of held funds in Article XI.

<details><summary>Lean definitions</summary>

```lean
condition "the excess has been paid" per valuation := overflowPaid
condition "title to those holdings has been settled" := Term.read (Q.holdingsTitle .settled)
act "amend clause 8.1" := fun (who : Actor) => Effect.amend who "Valuation"
act "amend the definition of held funds in Article XI" := fun (who : Actor) => Effect.amend who "held funds"
```

</details>

## IX. Representation and public acts

### 9.1 Representation of the Administrative Agent

Once the Administrative Agent has executed its operating agreement, the Founding Member has power to bind it.

<details><summary>Lean definitions</summary>

```lean
condition "the Administrative Agent has executed its operating agreement" := executed .agentCompanyAgreement
act "bind it" := bindAgent
```

</details>

### 9.2 Federal designations

Once an entity has executed its federal designation, the Founding Member is its responsible party for federal tax identification.

<details><summary>Lean definitions</summary>

```lean
condition "_ has executed its federal designation" := fun (e : Entity) => executed (.federalDesignation e)
status "_ is _'s responsible party for federal tax identification" := fun (who : Actor) (e : Entity) => Effect.einParty who e
```

</details>

### 9.3 Public acts

Once a dissolution decree has been entered for an entity, the Court of Chancery is the source of that decree for that entity. Once a cancellation of an entity's certificate has been entered, the Attorney General is the source of that cancellation of that entity's certificate.

<details><summary>Lean definitions</summary>

```lean
condition "_ has been entered for _" := fun (decree : Nat) (e : Entity) => Term.read (Q.publicAct decree e .decreeEntered)
status "_ is the source of _ for _" := fun (who : Actor) (decree : Nat) (e : Entity) => Effect.judicialDecree who decree e
condition "_ of _'s certificate has been entered" := fun (cancellation : Nat) (e : Entity) => Term.read (Q.publicAct cancellation e .cancellationEntered)
status "_ is the source of _ of _'s certificate" := fun (who : Actor) (cancellation : Nat) (e : Entity) => Effect.cancelCertificate who cancellation e
```

</details>

## X. The office

### 10.1 Office keys

A key counts as an office key under a version of the office software if the verifier has confirmed that that key is held inside a running copy of that version of the office software and that version of the office software takes effect.

<details><summary>Lean definitions</summary>

```lean
status "_ counts as an office key under _" := fun (key : String) (m : Measurement) => Effect.officeKey key m.digest
condition "the verifier has confirmed that _ is held inside a running copy of _" := fun (key : String) (m : Measurement) => Term.read (Q.attestation key m.digest .boundToInstance)
```

</details>

### 10.2 Isolation

Once autonomy has been attained, the office must keep its keys beyond the reach of every individual. Once autonomy has been attained, the office must keep its code beyond the reach of every individual except through Article IV.

<details><summary>Lean definitions</summary>

```lean
act "keep its keys beyond the reach of every individual" := fun (who : Actor) => Effect.officeDuty who .guardKeys
act "keep its code beyond the reach of every individual except through Article IV" := fun (who : Actor) => Effect.officeDuty who .guardCode
```

</details>

### 10.3 Records

Once autonomy has been attained, the office must sign every action into the company log. Once autonomy has been attained, the office must encrypt each private record to the key holders.

<details><summary>Lean definitions</summary>

```lean
act "sign every action into the company log" := fun (who : Actor) => Effect.officeDuty who .recordActions
act "encrypt each private record to the key holders" := fun (who : Actor) => Effect.officeDuty who .encryptPrivate
```

</details>

### 10.4 Certification

Once autonomy has been attained, the office must make each vendor call through an adapter that checks the call's certificate against this charter.

<details><summary>Lean definitions</summary>

```lean
act "make each vendor call through an adapter that checks the call's certificate against this charter" := fun (who : Actor) => Effect.officeDuty who .certifyCalls
```

</details>

## XI. Compliance

“Held funds” means the total of funds for held orders reported by the office.

<details><summary>Lean definitions</summary>

```lean
quantity "the total of funds for held orders" per valuation := heldFunds
```

</details>

### 11.1 Compliance policy

Each company must follow the compliance policy. A clause of the compliance policy is superior to each clause of this charter. A definition in this charter is superior to each definition in the compliance policy.

<details><summary>Lean definitions</summary>

```lean
act "follow the compliance policy" := followPolicy
status "_ is superior to each clause of this charter" := superior
status "_ is superior to each definition in the compliance policy" := superiorDefinition
```

</details>

### 11.2 Governing text

The Proviso reading is the reading that the pinned version of Proviso gives a sentence. The English text of this charter is superior to its Proviso reading.

<details><summary>Lean definitions</summary>

```lean
party "the Proviso reading" := pinnedProviso
party "the reading that the pinned version of Proviso gives a sentence" := pinnedProviso
status "the English text of this charter is superior to its Proviso reading" := Effect.superiorText "charter"
```

</details>

### 11.3 Signed entries

Once the designation schedule names an operator as the Founding Member, an operator entry counts as the Founding Member's written act if a registered key of that operator signed that entry.

<details><summary>Lean definitions</summary>

```lean
condition "the designation schedule names _ as the Founding Member" := fun (operator : String) => Term.read (Q.designation operator .foundingMember)
condition "_ of _ signed _" := fun (key operator entry : String) => Term.both (Term.read (Q.operatorKey operator key .registered)) (Term.read (Q.signedEntry entry key .verified))
status "_ counts as the Founding Member's written act" := founderWriting
```

</details>
