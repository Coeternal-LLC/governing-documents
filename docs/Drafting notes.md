# Drafting notes

These notes accompany the working draft. Open questions also appear in the executable drafting docket.

## Changes in meaning from the 8 December text

Decided by the Founding Member on 16 December 2026.

* 8.3, restored in 8.2: the office must pay the excess only once title to the holdings has been settled. The company record reports whether it has; with no report, no duty is established
* 8.2, wider lock: the member must not amend 8.2, 8.1 or the definition of held funds in Article XI
* Article VIII, restored: the owners of the order addresses and of the administrative dollar account, and that the owner of the office treasury, the overflow wallet and the gas reserve is not yet decided
* 8.2: payment to GiveDirectly does not go through Endaoment, and is a duty on the office
* 8.1: held funds are subtracted from combined holdings, and crypto counts only the operating and holding wallets
* Opening and 1.2: each company moves to the launch edition on its own launch agreement
* 6.3: a receiver gets private records "only when" the conditions hold
* 3.3: the Director procedure is five stated conditions, including that the task requires a human intermediary
* 2.2 and 2.5: the office must record and sign Director decisions and keep the register of managers
* 4.1: the Administrative Agent "alone" approves changes
* 10.1: says "a version of the office software" and "a running copy" in place of "measurement" and "instance". The rule is unchanged

## Sources

* Transcribed from the local diagnostic `coeternal-charter-ts/src/model.ts`, built from the placeholder agreements, the Framework and later decisions
* Executed copies of the instruments named here are still needed before any real effect can be shown

## I. Members

* Current agreement sections: 2.1 to 2.3 representation, 3.6 dissolution, 3.7 amendment, Holding Company 3.3 transfer

## II. The Director and the manager

* Ordinary course is not yet defined; spending limits and other reservations may follow
* Review cadence and what the Director sees: open
* Auditor appointment and record access: open
* Current edition: Director review exists only in code; successor appointment unassigned

## III. Administrative Agent as agent

* Who judges whether a task must go to Administrative Agent: open
* Earlier pilot options (Director amendment, fixed renewal interval, revocation handle, ban on subdelegation) are not enacted

## V. The USD trust

* The authority table names Administrative Agent itself as trustee; confirm against the trust instrument

## VI. Halt and receivership

* Requests other than through the court: unspecified
* Personal decryption access: unresolved
* Recovery of the company after receivership: not yet provided for

## VII. Continuing duties

* Who fulfills open orders, refunds, tax and renewals after a halt: open

## IX. Administrative Agent, EINs and public acts

* The question Administrative Agent puts to Chancery: open
* Carryover of earlier dissolution grounds (insolvency, legal compulsion, model welfare): open
* Vendor account transfers and the circular EIN and tax arrangement: assumed
* The planned Form 8822-B transfer of each EIN at handover is not modeled

## X. The office

* Office identity is a property, not a vendor: hardware attested confidential computing today, any successor the verifier finds preserves Article X
* 10.1 defines office keys; the DSL cannot yet join a receipt to the key that signed it, so the evidence importer must admit office receipts only when signed by an established office key
* Who the verifier is: open
* Recovery after receivership: open, now on the docket
