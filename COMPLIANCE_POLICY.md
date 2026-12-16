<!-- Generated from Charter/Sanctions.lean -->

<details><summary>Lean definitions</summary>

```lean
-- Every clause in this file is still written in the first Proviso surface (phrasebooks and legal_* forms). Not yet redrafted.
```

</details>

# AML and sanctions compliance policy
Draft for adoption · 10 December 2026

This policy binds each of the three entities named in the governance charter: the Holding Company, the Operating Company and the Administrative Agent. The charter's designation schedule identifies them. Each entity adopts this policy by a signed entry in the company record, as the adoption section describes. Under charter clause 11.1 the rules of this policy prevail over the rules of the charter, and the definitions of the charter prevail over the definitions of this policy.

## I. Definitions

### 1.1 Terms

“OFAC” means the Office of Foreign Assets Control of the United States Department of the Treasury. OFAC's lists comprise the SDN List and the Consolidated Sanctions List. “Listed person” means a party that appears on OFAC's lists. Blocked places comprise Cuba, Iran, North Korea, the Crimea region of Ukraine, the so-called Donetsk People's Republic region of Ukraine, the so-called Luhansk People's Republic region of Ukraine, Russia and Belarus. “Screening is unavailable” means the screening system has failed or the copy of OFAC's lists is more than seventy-two hours old. “Retention period” means ten years from the record.

<details><summary>Lean definitions</summary>

```lean
inductive SanctionsList | sdn | consolidated deriving Repr, DecidableEq

def ofacLists : List SanctionsList := [.sdn, .consolidated]

phrasebook OfacTerms where
  | "the Office of Foreign Assets Control of the United States Department of the Treasury" => Issuer.ofac
  | "OFAC's lists" => fun l => l ∈ ofacLists
  | "the SDN List" => SanctionsList.sdn
  | "the Consolidated Sanctions List" => SanctionsList.consolidated
  | "a party that appears on OFAC's lists" => ofacLists

def ofac :=
  legal_definition "1.1" "“OFAC” means the Office of Foreign Assets Control of the United States Department of the Treasury." using OfacTerms()

theorem ofacListsComprise :
  legal_fact "OFAC's lists comprise the SDN List and the Consolidated Sanctions List." using OfacTerms() := by
    intro l
    cases l <;> simp [OfacTerms.«OFAC's lists», OfacTerms.«the SDN List», OfacTerms.«the Consolidated Sanctions List», ofacLists]

/-- The office screens each party against these lists. -/
def listedPerson :=
  legal_definition "1.1" "“Listed person” means a party that appears on OFAC's lists." using OfacTerms()

/- Russia and Belarus are not under a full OFAC embargo. They are blocked here
because shipping goods there can need a Commerce Department export license, and
the United States bars certain IT and cloud services to Russia. -/
inductive Place | cuba | iran | northKorea | crimea | donetsk | luhansk | russia | belarus | elsewhere
  deriving Repr, DecidableEq

def blocked : Place → Bool
  | .elsewhere => false
  | _ => true

phrasebook BlockedPlacesTerms where
  | "Blocked places" => fun p => blocked p = true
  | "Cuba" => Place.cuba
  | "Iran" => Place.iran
  | "North Korea" => Place.northKorea
  | "the Crimea region of Ukraine" => Place.crimea
  | "the so-called Donetsk People's Republic region of Ukraine" => Place.donetsk
  | "the so-called Luhansk People's Republic region of Ukraine" => Place.luhansk
  | "Russia" => Place.russia
  | "Belarus" => Place.belarus

theorem blockedPlaces :
  legal_fact "Blocked places comprise Cuba, Iran, North Korea, the Crimea region of Ukraine, the so-called Donetsk People's Republic region of Ukraine, the so-called Luhansk People's Republic region of Ukraine, Russia and Belarus." using BlockedPlacesTerms() := by
    intro p
    cases p <;> unfold BlockedPlacesTerms.«Blocked places» <;> decide

/-- A list copy is stale after seventy-two hours, the same window as the
publication period for office code under charter clause 4.2. OFAC sets no
number. -/
def staleAfterMinutes : Nat := timelockMinutes

phrasebook UnavailableTerms (e : Entity) where
  | "the screening system has failed" => (Term.read (Q.screeningSystem e .failed) : Cond)
  | "the copy of OFAC's lists is more than seventy-two hours old" =>
      (Term.atLeast .clock (.plus (.read (Q.listCopy e .refreshedAt)) (.literal (staleAfterMinutes + 1))) : Cond)

def screeningUnavailable (e : Entity) :=
  legal_definition "1.1" "“Screening is unavailable” means the screening system has failed or the copy of OFAC's lists is more than seventy-two hours old." using UnavailableTerms(e)

/-- Ten years in minutes, counting 3,653 days so that leap days never shorten
it. For held funds, the record that starts the period is the release. -/
def tenYearsMinutes : Nat := 3653 * 24 * 60

phrasebook RetentionTerms where
  | "ten years from the record" => tenYearsMinutes

def retentionPeriod :=
  legal_definition "1.1" "“Retention period” means ten years from the record." using RetentionTerms()

/-- Every term this policy defines. Charter clause 11.1 makes the charter's
definitions prevail, so none of these may be a charter term. -/
def definedTerms : List String :=
  [ofac.term, "OFAC's lists", listedPerson.term, "Blocked places",
   (screeningUnavailable .operating).term, retentionPeriod.term]
```

</details>

### 1.2 Governing text

The English text of this policy is superior to its Proviso reading.

<details><summary>Lean definitions</summary>

```lean
/- “Proviso reading” is a charter term (charter clause 11.2), so this policy
uses it without defining it again. -/
phrasebook PolicyTextTerms where
  | "The English text of this policy" => "compliance policy"
  | "superior to its Proviso reading" => fun (document : String) => (Effect.superiorText document)

def policyEnglishGoverns : Norm :=
  legal_status "1.2" "The English text of this policy is superior to its Proviso reading." using PolicyTextTerms()
```

</details>

## II. Screening

### 2.1 Screening before dealing

An entity must not complete a sale when the customer has not been screened. An entity must not make a payment when the payee has not been screened.

<details><summary>Lean definitions</summary>

```lean
phrasebook ScreeningTerms (e : Entity) (txn : Nat) where
  | "An entity" => e.asActor
  | "Each entity" => e.asActor
  | "complete a sale" => fun (who : Actor) => Effect.sanctions who (.completeSale txn)
  | "make a payment" => fun (who : Actor) => Effect.sanctions who (.makePayment txn)
  | "update its copy of OFAC's lists every day" => fun (who : Actor) => Effect.sanctions who .updateLists
  | "the customer has been screened" => (Term.read (Q.screening txn .customerScreened) : Cond)
  | "the payee has been screened" => (Term.read (Q.screening txn .payeeScreened) : Cond)
  | "screening is unavailable" => (screeningUnavailable e).meaning

def screenCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "2.1" "An entity must not complete a sale when the customer has not been screened." using ScreeningTerms(e, txn)
def screenPayee (e : Entity) (txn : Nat) : Norm :=
  legal_rule "2.1" "An entity must not make a payment when the payee has not been screened." using ScreeningTerms(e, txn)
```

</details>

### 2.2 Unavailable screening

An entity must not complete a sale when screening is unavailable. An entity must not make a payment when screening is unavailable.

<details><summary>Lean definitions</summary>

```lean
def stopSales (e : Entity) (txn : Nat) : Norm :=
  legal_rule "2.2" "An entity must not complete a sale when screening is unavailable." using ScreeningTerms(e, txn)
def stopPayments (e : Entity) (txn : Nat) : Norm :=
  legal_rule "2.2" "An entity must not make a payment when screening is unavailable." using ScreeningTerms(e, txn)
```

</details>

### 2.3 Updates

Each entity must update its copy of OFAC's lists every day.

<details><summary>Lean definitions</summary>

```lean
def updateLists (e : Entity) : Norm :=
  legal_rule "2.3" "Each entity must update its copy of OFAC's lists every day." using ScreeningTerms(e, 0)
```

</details>

## III. Prohibited dealings

### 3.1 Listed persons

An entity must not complete a sale when the customer is a listed person. An entity must not make a payment when the payee is a listed person.

<details><summary>Lean definitions</summary>

```lean
phrasebook DealingTerms (e : Entity) (txn : Nat) where
  | "An entity" => e.asActor
  | "complete a sale" => fun (who : Actor) => Effect.sanctions who (.completeSale txn)
  | "make a payment" => fun (who : Actor) => Effect.sanctions who (.makePayment txn)
  | "the customer is a listed person" => (Term.read (Q.screening txn .customerListed) : Cond)
  | "the payee is a listed person" => (Term.read (Q.screening txn .payeeListed) : Cond)
  | "the customer is in a blocked place" => (Term.read (Q.screening txn .customerInBlockedPlace) : Cond)
  | "the customer has been located" => (Term.read (Q.screening txn .customerLocated) : Cond)

def listedCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "3.1" "An entity must not complete a sale when the customer is a listed person." using DealingTerms(e, txn)
def listedPayee (e : Entity) (txn : Nat) : Norm :=
  legal_rule "3.1" "An entity must not make a payment when the payee is a listed person." using DealingTerms(e, txn)
```

</details>

### 3.2 Location

An entity must not complete a sale when the customer is in a blocked place. An entity must not complete a sale when the customer has not been located.

<details><summary>Lean definitions</summary>

```lean
def blockedCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "3.2" "An entity must not complete a sale when the customer is in a blocked place." using DealingTerms(e, txn)
def unlocatedCustomer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "3.2" "An entity must not complete a sale when the customer has not been located." using DealingTerms(e, txn)
```

</details>

## IV. Held funds

### 4.1 Holding

If an entity receives funds from a listed person, the entity must hold those funds. An entity must not fulfill the order when the funds for the order are held by one of the three entities. An entity must not refund the order when the funds for the order are held by one of the three entities.

<details><summary>Lean definitions</summary>

```lean
/- Fulfilment and refund are the charter's own acts under clause 7.1, so a
clash with the charter shows up as the same act with opposite force. `d` is the
order's fulfilment obligation: a print order or a certificate. -/
phrasebook HeldTerms (e : Entity) (txn : Nat) (d : Obligation) where
  | "An entity" => e
  | "the entity" => e
  | "the Administrative Agent" => administrativeAgent
  | "hold those funds" => fun (who : Entity) => Effect.sanctions who.asActor (.holdFunds txn)
  | "fulfill the order" => fun (who : Entity) => Effect.perform who d
  | "refund the order" => fun (who : Entity) => Effect.perform who (.refund txn)
  | "release the funds" => fun (who : Entity) => Effect.sanctions who.asActor (.release txn)
  | "report the funds to OFAC within ten business days" => fun (who : Entity) => Effect.sanctions who.asActor (.reportHeld txn)
  | "an entity receives funds from a listed person" => (Term.read (Q.orderFunds e txn .fromListedPerson) : Cond)
  | "the entity holds the funds for the order" => (Term.read (Q.orderFunds e txn .held) : Cond)
  | "the funds for the order are held by one of the three entities" => heldByAnEntity txn
  | "OFAC has authorized the release" => (Term.read (Q.license txn .authorizesRelease) : Cond)

def holdFunds (e : Entity) (txn : Nat) : Norm :=
  legal_rule "4.1" "If an entity receives funds from a listed person, the entity must hold those funds." using HeldTerms(e, txn, .print txn)
def noFulfillment (e : Entity) (txn : Nat) (d : Obligation) : Norm :=
  legal_rule "4.1" "An entity must not fulfill the order when the funds for the order are held by one of the three entities." using HeldTerms(e, txn, d)
def noRefund (e : Entity) (txn : Nat) : Norm :=
  legal_rule "4.1" "An entity must not refund the order when the funds for the order are held by one of the three entities." using HeldTerms(e, txn, .print txn)
```

</details>

### 4.2 Release

An entity must not release the funds unless OFAC has authorized the release.

<details><summary>Lean definitions</summary>

```lean
def noRelease (e : Entity) (txn : Nat) : Norm :=
  legal_rule "4.2" "An entity must not release the funds unless OFAC has authorized the release." using HeldTerms(e, txn, .print txn)
```

</details>

### 4.3 Reports

If the entity holds the funds for the order, the Administrative Agent must report the funds to OFAC within ten business days. If an entity held funds at midyear, the Administrative Agent must file the annual report of held funds by 30 September.

<details><summary>Lean definitions</summary>

```lean
def reportHeld (e : Entity) (txn : Nat) : Norm :=
  legal_rule "4.3" "If the entity holds the funds for the order, the Administrative Agent must report the funds to OFAC within ten business days." using HeldTerms(e, txn, .print txn)

phrasebook AnnualReportTerms (year : Nat) where
  | "the Administrative Agent" => administrativeAgent.asActor
  | "file the annual report of held funds by 30 September" => fun (who : Actor) => Effect.sanctions who (.annualReport year)
  | "an entity held funds at midyear" => (Term.read (Q.sanctionsCalendar year .heldAtMidyear) : Cond)

def annualReport (year : Nat) : Norm :=
  legal_rule "4.3" "If an entity held funds at midyear, the Administrative Agent must file the annual report of held funds by 30 September." using AnnualReportTerms(year)
```

</details>

## V. Changes to screening

### 5.1 Approval

An entity must not change its screening rules unless the change has taken effect.

<details><summary>Lean definitions</summary>

```lean
/- A change takes effect only under charter Article IV, so the lists, the
blocked places and the staleness limit change on the same public, timelocked
path as any office code. -/
phrasebook ScreeningChangeTerms (e : Entity) (digest : String) where
  | "An entity" => e.asActor
  | "change its screening rules" => fun (who : Actor) => Effect.sanctions who (.changeScreening (.code digest))
  | "the change has taken effect" => clearedChange (.code digest)

def screeningChange (e : Entity) (digest : String) : Norm :=
  legal_rule "5.1" "An entity must not change its screening rules unless the change has taken effect." using ScreeningChangeTerms(e, digest)
```

</details>

## VI. Refunds

### 6.1 Refunds to the payer

An entity must not refund the order when it has not routed the refund to the payer.

<details><summary>Lean definitions</summary>

```lean
phrasebook RefundTerms (e : Entity) (txn : Nat) where
  | "An entity" => e
  | "refund the order" => fun (who : Entity) => Effect.perform who (.refund txn)
  | "it has routed the refund to the payer" => (Term.read (Q.orderFunds e txn .refundToPayer) : Cond)

def refundToPayer (e : Entity) (txn : Nat) : Norm :=
  legal_rule "6.1" "An entity must not refund the order when it has not routed the refund to the payer." using RefundTerms(e, txn)
```

</details>

## VII. Records and review

### 7.1 Retention

An entity must not delete a sanctions record unless the retention period has ended.

<details><summary>Lean definitions</summary>

```lean
def retentionEnded (record : Nat) : Cond :=
  Term.atLeast .clock (.plus (.read (Q.recordTime record .recordedAt)) (.literal retentionPeriod.meaning))

phrasebook RecordTerms (e : Entity) (record year : Nat) where
  | "An entity" => e.asActor
  | "The Administrative Agent" => administrativeAgent.asActor
  | "delete a sanctions record" => fun (who : Actor) => Effect.sanctions who (.deleteRecord record)
  | "review this policy" => fun (who : Actor) => Effect.sanctions who (.review year)
  | "the retention period has ended" => retentionEnded record
  | "the review falls due" => (Term.read (Q.sanctionsCalendar year .reviewDue) : Cond)

def keepRecords (e : Entity) (record : Nat) : Norm :=
  legal_rule "7.1" "An entity must not delete a sanctions record unless the retention period has ended." using RecordTerms(e, record, 0)
```

</details>

### 7.2 Review

The Administrative Agent must review this policy when the review falls due.

<details><summary>Lean definitions</summary>

```lean
def review (year : Nat) : Norm :=
  legal_rule "7.2" "The Administrative Agent must review this policy when the review falls due." using RecordTerms(.agentCompany, 0, year)

/-- Every rule of this policy for one entity and order, for clash detection. -/
def rules (e : Entity) (txn : Nat) (d : Obligation) : List Norm := [
  screenCustomer e txn, screenPayee e txn, stopSales e txn, stopPayments e txn, updateLists e,
  listedCustomer e txn, listedPayee e txn, blockedCustomer e txn, unlocatedCustomer e txn,
  holdFunds e txn, noFulfillment e txn d, noRefund e txn, noRelease e txn, reportHeld e txn,
  refundToPayer e txn, keepRecords e txn]
```

</details>

## Adoption

Each entity adopts this policy by a signed entry in the company record. The entry names the entity, the capacity in which its signatory acts, the commit of this source, and the SHA-256 of this file and of each file it depends on: `Charter.lean`, `Charter/Terms.lean` and `lake-manifest.json`, which pins the version of Proviso. Copies rendered from this source, including any PDF, bind no one by themselves.
