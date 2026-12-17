import Charter.Policy
import Charter.SanctionsChecks
import Charter.ProvisoChecks

/-! The compliance policy in Proviso against its earlier encoding: for each rule, the same force,
the same act, and the same answer on an empty record, on the held-order example, and on a record
of an approved change. -/
namespace Charter.Policy.Checks
open Legislation Charter Charter.Fixtures
open Charter.Policy.Clauses

def rows : List (List (Entry Q Unit)) :=
  [[], Charter.Sanctions.Checks.heldOrder, Charter.RestChecks.approved (.code "x"),
   [observation (.screening 7 .customerScreened) true "x", observation (.screening 7 .payeeScreened) false "x",
    observation (.screening 7 .customerListed) false "x", observation (.screening 7 .payeeListed) true "x",
    observation (.screening 7 .customerLocated) true "x", observation (.customerPlace 7 .iran .customerThere) true "x",
    observation (.screeningSystem .operating .failed) false "x", observationAt 0 (.listCopy .operating .refreshedAt) 0 "x",
    observationAt 0 (.recordTime 7 .recordedAt) 0 "x", observation (.sanctionsCalendar 2027 .heldAtMidyear) true "x",
    observation (.sanctionsCalendar 2027 .reviewDue) false "x"]]

def agree (a b : Norm) : Bool :=
  a.force == b.force && a.consequence == b.consequence &&
    rows.all fun r => a.condition.eval (records r) view == b.condition.eval (records r) view

def e : Entity := .operating
#guard agree («Screening before dealing».s1 e 7) (Sanctions.screenCustomer e 7)
#guard agree («Screening before dealing».s2 e 7) (Sanctions.screenPayee e 7)
#guard agree («Unavailable screening».s1 e 7) (Sanctions.stopSales e 7)
#guard agree («Unavailable screening».s2 e 7) (Sanctions.stopPayments e 7)
#guard agree (Updates.s1 e) (Sanctions.updateLists e)
#guard agree («Listed persons».s1 e 7) (Sanctions.listedCustomer e 7)
#guard agree («Listed persons».s2 e 7) (Sanctions.listedPayee e 7)
#guard agree (Location.s1 e 7) (Sanctions.blockedCustomer e 7)
#guard agree (Location.s2 e 7) (Sanctions.unlocatedCustomer e 7)
#guard agree (Holding.s1 e (.print 7)) (Sanctions.holdFunds e 7)
#guard agree (Holding.s2 e (.print 7)) (Sanctions.noFulfillment e 7 (.print 7))
#guard agree (Holding.s2 e (.certificate 7)) (Sanctions.noFulfillment e 7 (.certificate 7))
#guard agree (Holding.s3 e (.print 7)) (Sanctions.noRefund e 7)
#guard agree (Release.s1 e (.print 7)) (Sanctions.noRelease e 7)
#guard agree (Reports.s1 e (.print 7)) (Sanctions.reportHeld e 7)
#guard agree (Reports.s2 2027) (Sanctions.annualReport 2027)
#guard agree (Approval.s1 e (.code "x")) (Sanctions.screeningChange e "x")
#guard agree («Refunds to the payer».s1 e (.print 7)) (Sanctions.refundToPayer e 7)
#guard agree (Retention.s1 e 7) (Sanctions.keepRecords e 7)
#guard agree (Review.s1 2027) (Sanctions.review 2027)
#guard «Governing text».s1.consequence == Sanctions.policyEnglishGoverns.consequence
end Charter.Policy.Checks
