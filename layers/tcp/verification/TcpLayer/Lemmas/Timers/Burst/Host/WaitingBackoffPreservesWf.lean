import TcpLayer.Effect.SendStore.Icmp.LimitSegment
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanAck
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.Conn.ReopenNone
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

/-!
# Phase 4 (`TcpLayerTopTimersBurstHost`): `write_ok_of_built`, `offer_burst_le`,
`choose_len_retryBurst_le`, and Clauses 5–6 (`prepare_emit_burst_lt`, `prepare_unsent_burst_lt`)

Completes the `retryBurst` termination measure for `MeetsRfc.progress`.
- `write_ok_of_built`: `output.Conn.write c b out` always returns `true` when `b`
  came from `output.Conn.build c pl` and `out.length = b.header + b.plan.text`.
- `built_len_le_65535`: any `b` returned by `output.Conn.build` has total segment
  length `≤ 65535`.
- `offer_burst_le`, `choose_rows_cold_burst_le`, `choose_len_retryBurst_le`: host `retryBurst`
  never increases across `Tcp.choose_len`, and whenever `s'.prepared = .Row at_`, the
  prepared row `c` is ready for `write_ok_of_built` and `sent_row_progress`.
- `prepare_emit_burst_lt` (Clause 5) and `prepare_unsent_burst_lt` (Clause 6).
-/

/-! ## 1. `write_ok_of_built` and `built_len_le_65535` -/

theorem max_segment_len_val (net : fictionet_proto_tcp.segment.Network) (m : Usize)
    (h : fictionet_proto_tcp.segment.max_segment_len net = ok m) :
    m.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ∧
    65515 ≤ m.val ∧ m.val ≤ 65535 := by
  cases net <;> unfold fictionet_proto_tcp.segment.max_segment_len at h <;>
    obtain rfl := ok_inj h <;>
    simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]

/-! ## 2. Row well-formedness (`BurstRowWf`) and preservation across `offer` -/

/-- Monotonicity of `BurstRowWf` in the host clock `clk`. -/
theorem burstRowWf_mono {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {c1 c2 : U64} {row : conn.Conn Bf Rn}
    (hwf : BurstRowWf lwE c1 row) (hle : c1.val ≤ c2.val) :
    BurstRowWf lwE c2 row :=
  ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
   hwf.idle_exact, fun hft => by
     obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.ft hft
     exact ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, le_trans a10 hle, a11, a12, a13⟩,
   le_trans hwf.now_le hle, hwf.rto_cap⟩

/-- The row's first SYN is not still to be seated (`user.Conn.syn_unsent` is
false, user.rs): `plan_row` seats the ISS of a row whose ISN is due before it
plans (`seat_syn_iss`, lib.rs). -/
def SynSeated {Bf Rn : Type} (c : conn.Conn Bf Rn) : Prop :=
  ¬ (c.incarnation.isn = conn.Isn.Due ∧ (c.state = .SynSent ∨ c.state = .SynReceived) ∧
    c.send.max = c.send.iss)

/-- The occupying plan and the failed gate read that selected a standalone
acknowledgment. Only congestion state can change between planning and the
check. The later write updates timers. The row's clock is not before the check. -/
def DeniedRetransmission {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (prepared : conn.Conn B E) : Prop :=
  ∃ (source gate checked : conn.Conn B E) (plan : output.Plan) (at_ : U64),
    output.Conn.plan iR iM eR eM source = ok (.Segment plan) ∧
    { source with
      incarnation.congestion.cwnd := gate.incarnation.congestion.cwnd
      incarnation.cc := gate.incarnation.cc } = gate ∧
    plan.seq < gate.send.max ∧
    ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true ∧
    arrive.Conn.retransmission_allowed iR iM eR eM gate plan.flags at_ = ok (false, checked) ∧
    ({ checked with incarnation.timers := prepared.incarnation.timers } :
      conn.Conn B E) = prepared ∧
    at_.val ≤ prepared.now.val

/-- Post-`plan_row` readiness predicate for a prepared row `c` and `built`. -/
structure PreparedRowReady {Bf Rn : Type}
    (iR : core.convert.AsRef Bf (Slice U8)) (iM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (c : conn.Conn Bf Rn) (built : output.Built) (len : Usize) : Prop where
  len_eq : len.val = built.header.val + (UScalar.cast UScalarTy.Usize built.plan.text).val
  built_ok : output.Conn.build iR iM eR eM c built.plan = ok (some built)
  plan_facts : PlanFacts c built.plan
  cold_tx_sound : ColdTxSound c
  tx_ok : TxChecksumAndMtuOk c
  iss_una : c.send.iss.val ≤ c.send.una.val
  iss_next : c.send.iss.val ≤ c.send.next.val
  next_max : c.send.next.val ≤ c.send.max.val
  una_max : c.send.una.val ≤ c.send.max.val
  max_lt : c.send.max.val < seq.LIMIT.val
  rto_ge : 1000 ≤ c.rtt.rto.val
  ka_ms_ok : c.state ≠ .TimeWait → c.keep_alive_ms = seq.FAR ∨ 1 ≤ c.keep_alive_ms.val
  ut_ms_ok : c.state ≠ .TimeWait → c.user_timeout_ms = seq.FAR ∨ 1 ≤ c.user_timeout_ms.val
  idle_ok : IdleDeadlineOk c
  plan_origin : 0 < built.plan.text.val → ∃ source : conn.Conn Bf Rn,
    source.send = c.send ∧ source.sacked = c.sacked ∧
    output.Conn.plan iR iM eR eM source = ok (.Segment built.plan)
  live : HasFourTuple c.incarnation.state
  occupied_not_time_wait : (0 < built.plan.text.val ∨
    (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    c.state ≠ .TimeWait
  syn_seated : SynSeated c
  /-- A row whose SYN has not gone sends it (`TcpLayerTopTimersBurstSent.plan_unsent_syn`):
  with SND.MAX = ISS no retransmission can be denied, so the planned SYN is the segment. -/
  unsent_syn : c.incarnation.send.next = c.incarnation.send.iss →
    c.incarnation.send.max = c.incarnation.send.iss → c.incarnation.state ≠ .TimeWait →
    built.plan.flags.val.testBit 1 = true
  /-- An occupying plan with no resend owed starts at SND.NXT and is a SYN, text within the
  send window, a FIN alone, a persist probe or Limited Transmit (`PlanStart`). -/
  plan_start : TcpLayerTopTimersBurstSent.PlanStart c built.plan
  /-- The plan was made before the idle restart, or selected as the owed ACK
  after retransmission was denied. -/
  planner_source : (∃ source : conn.Conn Bf Rn,
    ({ source with incarnation.congestion.cwnd := c.incarnation.congestion.cwnd, incarnation.cc := c.incarnation.cc, now := c.now } : conn.Conn Bf Rn) = c ∧
    source.incarnation.congestion.cwnd.val = c.incarnation.congestion.cwnd.val ∧
    output.Conn.plan iR iM eR eM source = ok (.Segment built.plan)) ∨
    (built.plan.text = 0#u64 ∧ built.plan.flags = arrive.ACK ∧
      built.plan.seq = TcpEffect.emptySeqOf c.incarnation.send ∧ c.incarnation.ack_owed = true ∧
      DeniedRetransmission iR iM eR eM c)
  /-- A row that owes the first SYN,ACK after a crossing SYN, at SND.NXT = ISS, sends it: the
  planner plans the SYN,ACK there (`plan_unsent_syn`) and `retransmission_allowed` lets it go
  whatever R2 says. -/
  first_syn_ack : c.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed →
    c.incarnation.send.next = c.incarnation.send.iss → c.incarnation.state ≠ .TimeWait →
    built.plan.flags.val.testBit 1 = true

theorem PreparedRowReady.plan_source {Bf Rn : Type}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {c : conn.Conn Bf Rn} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len)
    (occupies : 0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    ∃ source : conn.Conn Bf Rn,
      ({ source with incarnation.congestion.cwnd := c.incarnation.congestion.cwnd, incarnation.cc := c.incarnation.cc, now := c.now } : conn.Conn Bf Rn) = c ∧
      source.incarnation.congestion.cwnd.val = c.incarnation.congestion.cwnd.val ∧
      output.Conn.plan iR iM eR eM source = ok (.Segment built.plan) := by
  rcases ready.planner_source with source | ⟨text, ack, _, _⟩
  · exact source
  · rw [text, ack, ack_bits_syn_fin] at occupies
    exact (occupies.elim (Nat.lt_irrefl 0) (fun h => h rfl)).elim

theorem PreparedRowReady.syn_received_no_fin {Bf Rn : Type}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {c : conn.Conn Bf Rn} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len)
    (hst : c.incarnation.state = .SynReceived) (hfin : c.incarnation.send.fin = .None) :
    (built.plan.flags &&& arrive.FIN) = 0#u8 := by
  by_contra hne
  have hocc : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    right
    intro hz
    apply hne
    apply UScalar.eq_of_val_eq
    have hv : (built.plan.flags.val &&& (arrive.SYN.val ||| arrive.FIN.val)) = 0 := congrArg UScalar.val hz
    change (built.plan.flags.val &&& arrive.FIN.val) = 0
    rw [arrive.SYN_val, arrive.FIN_val] at hv
    rw [arrive.FIN_val]
    have h1 : (built.plan.flags.val &&& (2 ||| 1)) &&& 1 = built.plan.flags.val &&& 1 := by
      rw [Nat.and_assoc]; rfl
    rw [← h1, hv]; rfl
  obtain ⟨source, hsrc_eq, _, hplan⟩ := ready.plan_source hocc
  have hsrc_st : source.incarnation.state = .SynReceived := by
    have h := congrArg (fun x : conn.Conn Bf Rn => x.incarnation.state) hsrc_eq
    exact h.trans hst
  have hsrc_fin : source.incarnation.send.fin = .None := by
    have h := congrArg (fun x : conn.Conn Bf Rn => x.incarnation.send.fin) hsrc_eq
    exact h.trans hfin
  generalize hpl : built.plan = pl at hplan hne
  cases (TcpEffect.plan_effect iR iM eR eM source _).mp hplan with
  | synReceived _ hsr =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM source _).mp hsr with
    | syn _ hsyn hseg =>
      obtain rfl := TcpEffect.segment_or_nothing_segment.mp hseg
      cases (TcpEffect.plan_syn_effect iR iM eR eM source _ _).mp hsyn with
      | syn _ =>
        apply hne
        dsimp only; rw [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      | ack _ hack =>
        have hpa := TcpEffect.plan_ack_some iR iM eR eM hack
        rw [hpa] at hne
        apply hne
        unfold TcpEffect.ackPlan; dsimp only; rw [arrive.ACK_eq, arrive.FIN_eq]; decide
    | fin _ hq _ _ =>
      rw [hsrc_fin] at hq; cases hq
    | ack _ _ hack hseg =>
      obtain rfl := TcpEffect.segment_or_nothing_segment.mp hseg
      have hpa := TcpEffect.plan_ack_some iR iM eR eM hack
      rw [hpa] at hne
      apply hne
      unfold TcpEffect.ackPlan; dsimp only; rw [arrive.ACK_eq, arrive.FIN_eq]; decide
  | ack hcl _ _ =>
    rcases hcl with h | h | h <;> rw [hsrc_st] at h <;> cases h
  | syn hss _ _ => rw [hsrc_st] at hss; cases hss
  | opened hop _ =>
    rcases hop with h | h | h | h | h | h <;> rw [hsrc_st] at h <;> cases h

theorem PreparedRowReady.path_retry_selected {Bf Rn : Type}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {c : conn.Conn Bf Rn} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len)
    (repair : TcpLayerTopTimersBurstSent.PlanPathRetryProgress c built.plan) :
    output.Conn.plan_path_retry iR iM eR eM c = ok (some built.plan) := by
  have occupies : 0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    cases repair.occupies with
    | data positive => exact Or.inl positive
    | fin pending sent empty flags before =>
      right
      rw [flags, arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]
      decide
  have beforeMax : built.plan.seq.val < c.incarnation.send.max.val := by
    cases repair.occupies with
    | data positive =>
      have noLater := repair.withinMax
      omega
    | fin pending sent empty flags before => exact before
  obtain ⟨source, rowEq, cwndVal, planned⟩ := ready.plan_source occupies
  have cwndEq : source.congestion.cwnd = c.congestion.cwnd := UScalar.eq_of_val_eq cwndVal
  rw [← cwndEq] at rowEq
  have sendEq : source.incarnation.send = c.incarnation.send := by
    have read := congrArg (fun row : conn.Conn Bf Rn => row.incarnation.send) rowEq
    exact read
  have resendEq : source.incarnation.resend = c.incarnation.resend := by
    have read := congrArg (fun row : conn.Conn Bf Rn => row.incarnation.resend) rowEq
    exact read
  have atMax : source.incarnation.send.next = source.incarnation.send.max := by
    rw [sendEq]
    exact repair.atMax
  have noResend : source.incarnation.resend = .No := resendEq.trans repair.noResend
  rcases TcpLayerTopTimersBurstSent.plan_owed_origin iR iM eR eM source built.plan
      (fun _ => by rw [sendEq]; exact ready.iss_una)
      (fun _ => by rw [sendEq]; exact ready.iss_next)
      (fun _ _ => by rw [sendEq, repair.atMax]; exact ready.una_max)
      (fun _ => by rw [sendEq]; exact ready.next_max)
      (fun _ => by rw [sendEq]; exact ready.una_max) planned occupies with
    atNext | ⟨first, _⟩ | ⟨lost, _⟩ | ⟨_, _, chosen⟩
  · have atEnd : built.plan.seq = c.incarnation.send.max := atNext.trans (atMax.trans (congrArg conn.Sending.max sendEq))
    rw [atEnd] at beforeMax
    exact (Nat.lt_irrefl _ beforeMax).elim
  · rw [noResend] at first
    cases first
  · rw [noResend] at lost
    cases lost
  · rw [← rowEq]
    exact (TcpEffect.plan_path_retry_context_eq iR iM eR eM source c.now c.incarnation.cc).trans chosen

/-- At the SYN cursor a prepared segment with SYN clear comes only from
retransmission denial. The ordinary planner would have selected the SYN. -/
theorem PreparedRowReady.denied_of_syn_cursor {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM row built len)
    (cursor : row.incarnation.send.next = row.incarnation.send.iss)
    (live : row.incarnation.state ≠ .TimeWait) (noSyn : built.plan.flags.val.testBit 1 = false) :
    DeniedRetransmission iR iM eR eM row := by
  rcases ready.planner_source with ⟨source, frame, _, run⟩ | ⟨_, _, _, _, denied⟩
  · have send := congrArg (fun r : conn.Conn B E => r.incarnation.send) frame
    have state := congrArg (fun r : conn.Conn B E => r.incarnation.state) frame
    change source.incarnation.send = row.incarnation.send at send
    change source.incarnation.state = row.incarnation.state at state
    obtain ⟨syn, _⟩ := plan_unsent_syn iR iM eR eM source built.plan run
      (by rwa [send]) (by rwa [state])
    exact Bool.noConfusion (noSyn.symm.trans syn)
  · exact denied

theorem refresh_cold_mask_coldTx {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c' = { c with incarnation.cold_mask := c'.incarnation.cold_mask } ∧ ColdTxSound c' := by
  obtain ⟨hrow, sound⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM c c' h
  exact ⟨hrow, sound.1⟩

theorem rtt_expire_bounded (cfg : RttSpec.Tcp.Config.Checked)
    (before : RttSpec.FiniteTcp.State) (syn : Bool) (hb : before.Bounded) :
    (RttSpec.FiniteTcp.expire cfg before syn).Bounded := by
  unfold RttSpec.FiniteTcp.State.Bounded RttSpec.FiniteTcp.expire
  exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, hb.2.2⟩

theorem and_eq_far_iff (a b : U64) : (a &&& b) = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  have hfar_bit : ∀ k : Nat, (hk : k < 64) → seq.FAR.bv[k] = true := by
    intro k hk
    have hbv : seq.FAR.bv = BitVec.allOnes 64 := by rewrite [seq.FAR_eq]; decide
    rw [hbv]; exact BitVec.getElem_allOnes k hk
  constructor
  · intro h
    have heq := congrArg UScalar.bv h
    constructor <;>
      apply UScalar.eq_of_val_eq <;>
      apply congrArg BitVec.toNat <;>
      apply BitVec.eq_of_getElem_eq <;>
      intro k hk
    · have := congrArg (fun v : BitVec 64 => v[k]) heq
      simp only [UScalar.bv_and, BitVec.getElem_and, hfar_bit k hk, Bool.and_eq_true] at this
      rw [hfar_bit k hk]; exact this.1
    · have := congrArg (fun v : BitVec 64 => v[k]) heq
      simp only [UScalar.bv_and, BitVec.getElem_and, hfar_bit k hk, Bool.and_eq_true] at this
      rw [hfar_bit k hk]; exact this.2
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getElem_eq; intro k hk
    simp [UScalar.bv_and, hfar_bit k hk]

theorem idle_due_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row self1 : conn.Conn B E) (b1 : Bool)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.incarnation.state)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (b1, self1)) :
    BurstRowWf lwE now self1 ∧ (b1 = false → HasFourTuple self1.incarnation.state) ∧
      rowMssBudget self1 ≤ rowMssBudget row ∧
      TcpLayerFlight.flightRetryWork self1.flight ≤ TcpLayerFlight.flightRetryWork row.flight ∧
      (PlanningFlightWf lwE row → PlanningFlightWf lwE self1) := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  obtain ⟨cl, r', hid_eq, hcl_t, hcl_f⟩ := TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM row now
    (fun _ => hiss) hwf.idle_exact
  rw [hid_eq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  cases cl with
  | true =>
    obtain ⟨_, rs, rsNone, hr'_eq⟩ := hcl_t rfl
    have hst : r'.incarnation.state = conn.State.Closed := by rw [hr'_eq]
    have hka_ms_r : r'.keep_alive_ms = row.keep_alive_ms := by rw [hr'_eq]
    have hut_ms_r : r'.user_timeout_ms = row.user_timeout_ms := by rw [hr'_eq]
    have hidle_r : r'.incarnation.idle = row.incarnation.idle := by rw [hr'_eq]
    have hka_at_r : r'.incarnation.keep_alive_at = seq.FAR := by rw [hr'_eq]
    have hut_at_r : r'.incarnation.user_timeout_at = seq.FAR := by rw [hr'_eq]
    have hka_ow_r : r'.incarnation.keep_alive_owed = conn.KeepAlive.No := by rw [hr'_eq]
    have htim_r : r'.incarnation.timers = conn.Timers.NONE := by rw [hr'_eq]
    have htw_r : r'.incarnation.tw_at_far = false := by rw [hr'_eq]
    have hnow_r : r'.now = row.now := by rw [hr'_eq]
    have hrto_r : r'.rtt = row.rtt := by rw [hr'_eq]
    refine ⟨⟨fun hc => (by change HasFourTuple r'.incarnation.state at hc; rw [hst] at hc; cases hc),
      fun hc => (by change HasFourTuple r'.incarnation.state at hc; rw [hst] at hc; cases hc),
      by rw [show r'.idle = row.idle from hidle_r,
             show r'.keep_alive_ms = row.keep_alive_ms from hka_ms_r,
             show r'.user_timeout_ms = row.user_timeout_ms from hut_ms_r]; exact hwf.idle_off_iff,
      fun _ => by change r'.incarnation.keep_alive_at = _; rw [hka_at_r],
      fun _ => by change r'.incarnation.timers.wake = _; rw [htim_r, conn.Timers.NONE_eq],
      fun hc => (by change r'.incarnation.state = _ at hc; rw [hst] at hc; cases hc),
      ⟨by change r'.incarnation.timers.idle.val = min r'.incarnation.keep_alive_at.val r'.incarnation.user_timeout_at.val
          rw [htim_r, hka_at_r, hut_at_r, conn.Timers.NONE_eq]; simp,
       fun _ => ⟨by change r'.incarnation.keep_alive_at = _; exact hka_at_r,
                 by change r'.incarnation.user_timeout_at = _; exact hut_at_r⟩,
       fun _ => ⟨by change r'.incarnation.keep_alive_at.val = _; rw [hka_at_r]; unfold keepAliveDeadline; simp [hst],
                 by change r'.incarnation.user_timeout_at.val = _; rw [hut_at_r]; unfold userTimeoutDeadline; simp [hst]⟩⟩,
      fun hc => (by change HasFourTuple r'.incarnation.state at hc; rw [hst] at hc; cases hc),
      by rw [hnow_r]; exact hwf.now_le,
      fun hc => (by change HasFourTuple r'.incarnation.state at hc; rw [hst] at hc; cases hc)⟩,
      fun hc => (by cases hc), ?_, ?_, ?_⟩
    · simp [rowMssBudget, hst]
    · rw [hr'_eq]
      simp only [TcpLayerFlight.flightRetryWork_cancelled, Nat.zero_le]
    · intro _
      rw [hr'_eq]
      exact ⟨FlightWf.of_clear _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
  | false =>
    obtain ⟨_, hbranch⟩ := hcl_f rfl
    rcases hbranch with ⟨_, rfl⟩ | ⟨row1, ⟨ka, ut, idle_t, wake_t⟩, hr'_eq, rearmed⟩
    · exact ⟨hwf, (fun _ => hft), le_refl _, le_refl _, id⟩
    · subst hr'_eq
      let updated : conn.Conn B E :=
        { row1 with
          incarnation.timers := { row1.incarnation.timers with idle := idle_t, wake := wake_t }
          incarnation.keep_alive_at := ka
          incarnation.user_timeout_at := ut }
      have frames :
          updated.state = row.state ∧ updated.send = row.send ∧ updated.rtt = row.rtt ∧
          updated.rtt_config = row.rtt_config ∧ updated.settings = row.settings ∧
          updated.idle = row.idle ∧ updated.sacked = row.sacked ∧ updated.resend = row.resend ∧
          updated.ends = row.ends ∧ updated.tx_base_sum = row.tx_base_sum ∧
          updated.tx_max_len = row.tx_max_len ∧ updated.ecn = row.ecn ∧
          updated.agreed = row.agreed ∧ updated.send_cold = row.send_cold ∧
          updated.early = row.early ∧ updated.cold_mask = row.cold_mask ∧
          updated.congestion = row.congestion ∧ updated.reopen = row.reopen ∧
          updated.now = row.now ∧ updated.keep_alive_from.val ≤ now.val := by
        rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, hka_le⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, hka_le⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, hka_le⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, le_refl _⟩
      obtain ⟨stateSame, sendSame, rttSame, cfgSame, settingsSame, idleSame, sackedSame, resendSame,
        endsSame, sumSame, lengthSame, ecnSame, agreedSame, coldSame, earlySame, maskSame,
        congestionSame, _, clockSame, kaClock⟩ := frames
      have idleOn : updated.idle = .On := idleSame.trans rearmed.idle_on
      have kaSetting : updated.keep_alive_ms = row.keep_alive_ms :=
        congrArg conn.Settings.keep_alive_ms settingsSame
      have utSetting : updated.user_timeout_ms = row.user_timeout_ms :=
        congrArg conn.Settings.user_timeout_ms settingsSame
      have hka_d : kaDeadline updated = keepAliveDeadline row1 := by
        rw [kaDeadline_eq_keepAliveDeadline]; rfl
      have hut_d : utDeadline updated = userTimeoutDeadline row1 := by
        rw [utDeadline_eq_userTimeoutDeadline _ (fun _ => by rw [sendSame]; exact hiss)]; rfl
      have cold : ColdTxSound updated := by
        intro hct
        unfold coldTx at hct
        have tosSame : updated.tos = row.tos := congrArg conn.Settings.tos settingsSame
        have hopsSame : updated.hop_limit = row.hop_limit := congrArg conn.Settings.hop_limit settingsSame
        rw [tosSame, hopsSame, ecnSame, agreedSame, coldSame, congestionSame, stateSame, sendSame,
          earlySame, settingsSame] at hct
        change (updated.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
        rw [maskSame]
        exact hcm hct
      have checksum : TxChecksumAndMtuOk updated := by
        unfold TxChecksumAndMtuOk at htx ⊢
        rwa [endsSame, sumSame, lengthSame]
      change BurstRowWf lwE now updated ∧ (false = false → HasFourTuple updated.state) ∧
        rowMssBudget updated ≤ rowMssBudget row ∧
        TcpLayerFlight.flightRetryWork updated.flight ≤ TcpLayerFlight.flightRetryWork row.flight ∧
        (PlanningFlightWf lwE row → PlanningFlightWf lwE updated)
      refine ⟨{
        ka_ms_ok := ?_
        ut_ms_ok := ?_
        idle_off_iff := ?_
        idle_off_ka := ?_
        closed_wake := ?_
        listen_wake := ?_
        idle_exact := ?_
        ft := ?_
        now_le := ?_
        rto_cap := ?_ }, ?_, ?_, ?_, ?_⟩
      · rw [stateSame, kaSetting]
        exact hwf.ka_ms_ok
      · rw [stateSame, utSetting]
        exact hwf.ut_ms_ok
      · rw [idleSame, kaSetting, utSetting]
        exact hwf.idle_off_iff
      · intro off
        rw [idleOn] at off
        cases off
      · intro closed
        rw [stateSame] at closed
        simp [HasFourTuple, closed] at hft
      · intro listen
        rw [stateSame] at listen
        simp [HasFourTuple, listen] at hft
      · exact ⟨rearmed.idle_val, (fun off => by rw [idleOn] at off; cases off), fun _ => ⟨rearmed.keep_alive_val, rearmed.user_timeout_val⟩⟩
      · intro _
        refine ⟨cold, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kaClock, ?_, checksum, ?_⟩
        · rwa [sendSame]
        · rwa [sendSame]
        · rwa [stateSame, sendSame]
        · rwa [sendSame]
        · rwa [sendSame]
        · rwa [sendSame]
        · rwa [cfgSame]
        · rwa [rttSame]
        · rwa [rttSame]
        · rwa [cfgSame]
        · exact ⟨rearmed.idle_val, Nat.le_of_eq (rearmed.keep_alive_val.trans hka_d.symm), Nat.le_of_eq (rearmed.user_timeout_val.trans hut_d.symm), fun _ _ => idleOn⟩
        · rwa [stateSame, resendSame, sackedSame, sendSame]
      · rw [clockSame]
        exact hwf.now_le
      · rw [stateSame, cfgSame, rttSame]
        exact hwf.rto_cap
      · intro _
        rw [stateSame]
        exact hft
      · apply le_of_eq
        exact rowMssBudget_eq stateSame (congrArg conn.Agreed.send_mss agreedSame)
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact le_refl _
      · intro flight
        rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact flight.kept rfl rfl rfl

theorem retransmit_timeout_idle_ok {B E : Type}
    (row c_res : conn.Conn B E)
    (hidle : IdleDeadlineOk row)
    (_hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hgt : row.incarnation.send.una.val < row.incarnation.send.max.val)
    (h1 : c_res.incarnation.timers.idle = row.incarnation.timers.idle)
    (h2 : c_res.incarnation.keep_alive_at = row.incarnation.keep_alive_at)
    (h3 : c_res.incarnation.user_timeout_at = row.incarnation.user_timeout_at)
    (h4 : c_res.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed)
    (h5 : c_res.incarnation.idle = row.incarnation.idle)
    (h6 : c_res.incarnation.state = row.incarnation.state)
    (h7 : c_res.incarnation.send.iss = row.incarnation.send.iss)
    (h8 : c_res.incarnation.send.una = row.incarnation.send.una)
    (h9 : c_res.incarnation.send.max = row.incarnation.send.max)
    (h10 : c_res.incarnation.send.window = row.incarnation.send.window)
    (h11 : c_res.settings.user_timeout_ms = row.settings.user_timeout_ms)
    (h12 : c_res.incarnation.probe_answered = row.incarnation.probe_answered)
    (h13 : c_res.incarnation.outstanding_since = row.incarnation.outstanding_since)
    (hho_same : TcpEffect.halfOpenPassive c_res = TcpEffect.halfOpenPassive row)
    (hno_ho : TcpEffect.halfOpenPassive row = false ∨ row.settings.user_timeout_ms = seq.FAR) :
    IdleDeadlineOk c_res := by
  refine ⟨by rw [h1, h2, h3]; exact hidle.1, ?_, ?_, fun hnt ho => by rw [h5]; exact hidle.2.2.2 (h6 ▸ hnt) (h4 ▸ ho)⟩
  · have hne : row.incarnation.send.max ≠ row.incarnation.send.una := fun heq => by have := congrArg UScalar.val heq; omega
    have hka1 : kaDeadline row = seq.FAR.val := by unfold kaDeadline keepAliveDeadline; simp [hne]
    have hka2 : kaDeadline c_res = seq.FAR.val := by unfold kaDeadline keepAliveDeadline; rw [h8, h9]; simp [hne]
    rw [h2, hka2, ← hka1]; exact hidle.2.1
  · have hut_eq : utDeadline c_res = utDeadline row := by
      unfold utDeadline; rw [h11, h6, h10, h12, h7, h8, h9, h13, hho_same]
      by_cases hms : row.settings.user_timeout_ms = seq.FAR
      · simp [hms]
      · have hho_f : TcpEffect.halfOpenPassive row = false := hno_ho.resolve_right hms
        simp only [hms, hho_f, Bool.false_eq_true, ↓reduceIte]
        cases row.incarnation.state with
        | Closed | Listen | TimeWait => rfl
        | _ =>
          by_cases hza : row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧ row.incarnation.send.iss.val < row.incarnation.send.una.val <;>
            simp [hza, hgt]
    rw [h3, hut_eq]; exact hidle.2.2.1

theorem stopped_burst_wf {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {now : U64} {row : conn.Conn B E}
    (state : row.state = .Closed ∨ row.state = .Listen)
    (timers : row.timers = conn.Timers.NONE)
    (ka : row.keep_alive_at = seq.FAR) (ut : row.user_timeout_at = seq.FAR)
    (idle : row.idle = .Off ↔ row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
    (clock : row.now.val ≤ now.val) : BurstRowWf lwE now row := by
  have noTuple : ¬ HasFourTuple row.state := by
    rcases state with st | st <;> simp [HasFourTuple, st]
  refine {
    ka_ms_ok := fun h _ => (noTuple h).elim
    ut_ms_ok := fun h _ => (noTuple h).elim
    idle_off_iff := idle
    idle_off_ka := fun _ => ka
    closed_wake := fun _ => by simp [timers, conn.Timers.NONE_eq]
    listen_wake := fun _ => by simp [timers, conn.Timers.NONE_eq]
    idle_exact := ⟨by simp [timers, ka, ut, conn.Timers.NONE_eq], fun _ => ⟨ka, ut⟩, fun _ => ?_⟩
    ft := fun h => (noTuple h).elim
    now_le := clock
    rto_cap := fun h => (noTuple h).elim }
  rcases state with st | st <;> simp [keepAliveDeadline, userTimeoutDeadline, st, ka, ut]

/-- The deferred first retry keeps the sender and reinstalls exact idle deadlines. -/
theorem waiting_backoff_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {lwE : PoolProofs.Lawful eR eM} {clock : U64}
    (row after : conn.Conn B E) (now : U64) (syn : Bool)
    (wf : BurstRowWf lwE clock row) (tuple : HasFourTuple row.state)
    (_unheld : row.ecn.timer_hold = false)
    (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok after) :
    BurstRowWf lwE clock after ∧ ((after.state = .Closed ∨ after.state = .Listen) → after.timers = conn.Timers.NONE) ∧
      rowMssBudget after = rowMssBudget row ∧ after.flight = row.flight ∧
      (PlanningFlightWf lwE row → PlanningFlightWf lwE after) := by
  obtain ⟨cold, iss, start, una, next, sendMax, limit, cfg, bounded, _, floor, kaFrom, _, checksum, loss⟩ := wf.ft tuple
  have extractRun : ∃ (rtt : fictionet_core.rtt.Tcp) (rto : U64),
      fictionet_core.rtt.Tcp.expire row.incarnation.rtt_config row.incarnation.rtt syn = ok rtt ∧
      let pending := TcpEffect.backoffArmed row now syn rtt rto
      (do
        let active ← alive.Conn.idle_on iR iM eR eM pending
        if active then do
          let s1 ← alive.Conn.arm_idle iR iM eR eM pending
          let b1 ← seq.reached s1.incarnation.keep_alive_at now
          if b1 then do
            let s2 ← alive.Conn.owe_keep_alive iR iM eR eM s1 now
            alive.Conn.arm_idle iR iM eR eM s2
          else ok s1
        else ok pending) = ok after := by
    match (TcpEffect.backoff_waiting_first_effect iR iM eR eM row now syn after).mp run with
    | .idle_off (t := rtt) (rto := rto) (expire_ok := hexp) (idle_false := hio) .. =>
      refine ⟨rtt, rto, hexp, ?_⟩
      dsimp only
      rw [hio, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | .idle_quiet (t := rtt) (rto := rto) (expire_ok := hexp) (idle_true := hio)
        (arm1_ok := ha1) (ka_not_due := hka) .. =>
      refine ⟨rtt, rto, hexp, ?_⟩
      dsimp only
      rw [hio, bind_ok]
      simp only [↓reduceIte]
      rw [ha1, bind_ok, hka, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | .idle_keep_alive (t := rtt) (rto := rto) (expire_ok := hexp) (idle_true := hio)
        (arm1_ok := ha1) (ka_due := hka) (ka_ok := hkd) (arm2_ok := ha2) .. =>
      refine ⟨rtt, rto, hexp, ?_⟩
      dsimp only
      rw [hio, bind_ok]
      simp only [↓reduceIte]
      rw [ha1, bind_ok, hka, bind_ok]
      simp only [↓reduceIte]
      rw [hkd, bind_ok, ha2]
  obtain ⟨rtt, rto, expiry, run⟩ := extractRun
  let pending := TcpEffect.backoffArmed row now syn rtt rto
  have selected := RttProofs.tcp_expire_spec row.rtt_config row.rtt syn cfg bounded
  rw [expiry] at selected
  have rttRead : RttProofs.tcp rtt =
      RttSpec.FiniteTcp.expire ⟨RttProofs.config row.rtt_config, cfg⟩ (RttProofs.tcp row.rtt) syn := by
    simpa using selected
  have boundedNext : (RttProofs.tcp rtt).Bounded := by
    rw [rttRead]
    exact rtt_expire_bounded _ _ _ bounded
  have rttNext : (RttProofs.tcp rtt).rto = min RttSpec.clockLimit
      (match (RttProofs.config row.rtt_config).maximum with
      | none => max (RttProofs.config row.rtt_config).minimum (2 * row.rtt.rto.val)
      | some cap => min cap (max (RttProofs.config row.rtt_config).minimum (2 * row.rtt.rto.val))) := by
    rw [rttRead, RttFacts.expire_eq]
    rfl
  have floorNext : 1000 ≤ rtt.rto.val := by
    change 1000 ≤ (RttProofs.tcp rtt).rto
    rw [rttNext]
    have clockFloor : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
    have cfgFloor : 1000 ≤ (RttProofs.config row.rtt_config).minimum := floor
    refine le_min clockFloor ?_
    cases ceiling : (RttProofs.config row.rtt_config).maximum with
    | none => exact le_max_of_le_left cfgFloor
    | some cap =>
      have cfgCap := (cfg.2.2.2 cap ceiling).2
      exact le_min (cfgFloor.trans (cfg.2.2.1.trans cfgCap)) (le_max_of_le_left cfgFloor)
  have capNext : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → rtt.rto.val ≤ cap := by
    intro cap ceiling
    change (RttProofs.tcp rtt).rto ≤ cap
    rw [rttNext, ceiling]
    exact min_le_of_right_le (min_le_left _ _)
  have shape : ∃ (ko : conn.KeepAlive) (ackOwed : Bool) (timers : conn.Timers) (ka ut : U64),
      after = { pending with
        incarnation.keep_alive_owed := ko
        incarnation.ack_owed := ackOwed
        incarnation.timers := timers
        incarnation.keep_alive_at := ka
        incarnation.user_timeout_at := ut } ∧
      timers.retransmit = pending.timers.retransmit ∧
      timers.idle.val = min ka.val ut.val ∧
      (row.idle = .Off → ka = seq.FAR ∧ ut = seq.FAR ∧ ko = conn.KeepAlive.No) ∧
      ka.val = keepAliveDeadline { pending with incarnation.keep_alive_owed := ko } ∧
      ut.val = userTimeoutDeadline pending := by
    change (do
      let active ← alive.Conn.idle_on iR iM eR eM pending
      if active then do
        let s1 ← alive.Conn.arm_idle iR iM eR eM pending
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.owe_keep_alive iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1
      else ok pending) = ok after at run
    by_cases off : row.idle = .Off
    · have inactive : alive.Conn.idle_on iR iM eR eM pending = ok false := by
        change (match row.idle with | .Off => ok false | .On => ok true) = _
        rw [off]
      rw [inactive, bind_ok] at run
      obtain rfl := ok_inj run
      obtain ⟨kaFar, utFar⟩ := wf.idle_exact.2.1 off
      obtain ⟨kaOff, utOff⟩ := wf.idle_off_iff.1 off
      refine ⟨conn.KeepAlive.No, pending.ack_owed, pending.timers, pending.keep_alive_at,
        pending.user_timeout_at, rfl, rfl, wf.idle_exact.1, (fun _ => ⟨kaFar, utFar, rfl⟩), ?_, ?_⟩
      · change row.keep_alive_at.val = _
        rw [kaFar]
        simp [keepAliveDeadline, pending, conn.Conn.keep_alive_ms, kaOff]
      · change row.user_timeout_at.val = _
        rw [utFar]
        simp [userTimeoutDeadline, pending, conn.Conn.user_timeout_ms, utOff]
    · have on : row.idle = .On := by
        cases state : row.idle
        · exact (off state).elim
        · rfl
      have active : alive.Conn.idle_on iR iM eR eM pending = ok true := by
        change (match row.idle with | .Off => ok false | .On => ok true) = _
        rw [on]
      rw [active, bind_ok] at run
      obtain ⟨ko, ackOwed, ackAt, -, -, armRun⟩ :=
        TcpLayerTopTimersBackoffIdle.backoff_idle_tail iR iM eR eM pending after now rfl run
      obtain ⟨ka, ut, idleClock, wake, result, kaRead, utRead, idleRead, _⟩ :=
        TcpLayerTopTimersTickRow.arm_idle_spec iR iM eR eM
          { pending with
            incarnation.keep_alive_owed := ko
            incarnation.ack_owed := ackOwed
            incarnation.timers := { pending.timers with ack := ackAt } } (fun _ => iss)
      have final := ok_inj (armRun.symm.trans result)
      exact ⟨ko, ackOwed, { pending.timers with ack := ackAt, idle := idleClock, wake }, ka, ut,
        final, rfl, idleRead, fun h => (off h).elim, kaRead, utRead⟩
  obtain ⟨ko, ackOwed, timers, ka, ut, shape, retxSame, idleRead, disabled, kaRead, utRead⟩ := shape
  subst shape
  let armed : conn.Conn B E :=
    { pending with
      incarnation.keep_alive_owed := ko
      incarnation.ack_owed := ackOwed
      incarnation.timers := timers
      incarnation.keep_alive_at := ka
      incarnation.user_timeout_at := ut }
  change BurstRowWf lwE clock armed ∧ ((armed.state = .Closed ∨ armed.state = .Listen) → armed.timers = conn.Timers.NONE) ∧
    rowMssBudget armed = rowMssBudget row ∧ armed.flight = row.flight ∧
      (PlanningFlightWf lwE row → PlanningFlightWf lwE armed)
  have active : ¬ (armed.state = .Closed ∨ armed.state = .Listen) := by
    change ¬ (row.state = .Closed ∨ row.state = .Listen)
    rintro (st | st) <;> simp [HasFourTuple, st] at tuple
  have idleOk : IdleDeadlineOk armed := by
    have snd : HasFourTuple armed.state → armed.send.iss.val ≤ armed.send.una.val := fun _ => iss
    refine ⟨idleRead, ?_, ?_, ?_⟩
    · rw [kaDeadline_eq_keepAliveDeadline]
      exact le_of_eq kaRead
    · rw [utDeadline_eq_userTimeoutDeadline armed snd]
      have hut_armed : userTimeoutDeadline armed = userTimeoutDeadline pending := by
        have hho : TcpEffect.halfOpenPassive armed = TcpEffect.halfOpenPassive pending := rfl
        have hleft : TcpEffect.resendLeft armed = TcpEffect.resendLeft pending := rfl
        unfold userTimeoutDeadline
        simp only [armed, conn.Conn.timers, retxSame, hho, hleft]
      rw [hut_armed]
      exact le_of_eq utRead
    · intro _ ho
      change row.incarnation.idle = .On
      cases hi : row.incarnation.idle with
      | Off =>
        have hno := (disabled hi).2.2
        change ko = conn.KeepAlive.Owed at ho
        rw [hno] at ho
        cases ho
      | On => rfl
  refine ⟨{
    ka_ms_ok := wf.ka_ms_ok
    ut_ms_ok := wf.ut_ms_ok
    idle_off_iff := wf.idle_off_iff
    idle_off_ka := fun h => (disabled h).1
    closed_wake := fun h => (active (Or.inl h)).elim
    listen_wake := fun h => (active (Or.inr h)).elim
    idle_exact := ⟨idleRead, fun h => ⟨(disabled h).1, (disabled h).2.1⟩, fun _ => ⟨kaRead, by
      have hut_armed : userTimeoutDeadline armed = userTimeoutDeadline pending := by
        have hho : TcpEffect.halfOpenPassive armed = TcpEffect.halfOpenPassive pending := rfl
        have hleft : TcpEffect.resendLeft armed = TcpEffect.resendLeft pending := rfl
        unfold userTimeoutDeadline
        simp only [armed, conn.Conn.timers, retxSame, hho, hleft]
      rw [hut_armed]; exact utRead⟩⟩
    ft := fun _ => ⟨cold, iss, start, una, next, sendMax, limit, cfg, boundedNext, floorNext,
      floor, kaFrom, idleOk, checksum, loss⟩
    now_le := wf.now_le
    rto_cap := fun _ => capNext }, (fun h => (active h).elim), rfl, rfl, fun flight => flight.kept rfl rfl rfl⟩

theorem retransmission_allowed_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E) (flags : U8) (b : Bool)
    (hwf : BurstRowWf lwE clk row)
    (h : arrive.Conn.retransmission_allowed iR iM eR eM row flags now = ok (b, row')) :
    BurstRowWf lwE clk row' := by
  obtain ⟨allow, after, run, blocked, allowed⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM row flags now
  rw [run] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  cases allow
  · rw [(blocked rfl).2]
    refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake,
      hwf.listen_wake, hwf.idle_exact, ?_, hwf.now_le, hwf.rto_cap⟩
    intro tuple
    obtain ⟨cold, iss, start, una, next, sendMax, limit, cfg, rtt, floor, minRto, clock, idle, tx, _⟩ := hwf.ft tuple
    exact ⟨cold, iss, start, una, next, sendMax, limit, cfg, rtt, floor, minRto, clock, idle, tx,
      fun _ impossible => by cases impossible⟩
  · rw [(allowed rfl).1]
    exact hwf

section HostBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## 3. `offer_burst_le` and loop-level `choose_len_retryBurst_le` -/

/-- `close_row` keeps `BurstRowWf`: the closed row has no four-tuple, no timers and no
deadlines, and its clock reading is the row's. -/
theorem close_row_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (c1 c2 : conn.Conn B E)
    (hwf : BurstRowWf lwE clk c1)
    (hcl : arrive.Conn.close_row iR iM eR eM c1 = ok c2) :
    BurstRowWf lwE clk c2 ∧ rowMssBudget c2 ≤ rowMssBudget c1 := by
  obtain ⟨_, closed, _, run, shape, _, noneSaved, _, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM c1
  rw [run] at hcl
  obtain rfl := ok_inj hcl
  rw [shape]
  refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le, ?_⟩
  simp [rowMssBudget, noneSaved]

/-- Unvisited-slot well-formedness loop invariant for `choose_rows_cold_loop`,
`choose_len_loop0`, and `choose_len_loop1`. -/
def UnvisitedWf
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s : Tcp M Bf Rn Rw Ow) (count at_ seen : Usize) : Prop :=
  ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
    BurstRowWf lwE s.clock row

private theorem cycDist_step_host (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist; split at hat1 <;> (subst hat1; split <;> split <;> omega)

theorem unvisitedWf_step
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    {s s1 : Tcp M Bf Rn Rw Ow} {count at_ at1 seen seen1 : Usize}
    (hlt : seen.val < count.val) (hat : at_.val < count.val)
    (hseen1 : seen1.val = seen.val + 1) (hat1 : at1.val = at_.val + 1)
    (hclk : s.clock.val ≤ s1.clock.val)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (huv : UnvisitedWf mem lwE s count at_ seen) :
    let nextAt : Usize := if at1 = count then 0#usize else at1
    nextAt.val < count.val ∧ UnvisitedWf mem lwE s1 count nextAt seen1 := by
  intro nextAt
  have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
    dsimp [nextAt]; split
    · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
      simp [h1]
    · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
      simp [h1, hat1]
  refine ⟨by rw [hnv]; split <;> omega, fun j row hj hdist hrow1 => ?_⟩
  have hne : j ≠ at_ := by
    intro heq; subst heq
    have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
      unfold cycDist; rw [hnv]; split <;> (split <;> omega)
    omega
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) := by
    rw [← hother j hne]; exact hrow1
  have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
  have ⟨_, hds⟩ := cycDist_step_host count.val at_.val nextAt.val j.val hat hj hne_v hnv
  exact burstRowWf_mono (huv j row hj (by omega) hrow0) hclk

end HostBurst

variable {M Bf Rn Rw Ow : Type}

/-- A too-large refusal checks the selected row against the supplied segment or path limit.
A smaller MSS leaves that row ready for another preparation, with the clock
stepped to `now`. -/
theorem too_large_chosen_row_readback
    {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow}
    {now : U64} {limit : icmp.Limit} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (selected : s.prepared = .Row i)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (run : Tcp.too_large_chosen mem s now limit = ok after) :
    ∃ checked,
      icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row limit 0#u16 0#u16 = ok checked ∧
      checked.send_buffer.storage = row.send_buffer.storage ∧
      (if checked.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss then do
        let (_, stepped) ← Tcp.step_clock mem { s with rows := back (some checked), prepared := .Nothing } now
        ok stepped
      else Tcp.unsent_chosen mem { s with rows := back (some checked) } now) = ok after := by
  simp only [TcpEffect.Tcp.too_large_chosen_eq] at run
  rw [selected] at run
  simp only [read, bind_ok, uncurry_apply_pair] at run
  obtain ⟨checked, mtu, run⟩ := Library.bind_ok_inv run
  refine ⟨checked, mtu, TcpSendStore.limit_segment_storage mtu, ?_⟩
  simpa only [selected] using run

/-- The existing canonical established guard forces the matched native
sender past ISS, including rows whose concrete close phase differs. -/
theorem established_row_una_gt_iss
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (live : established inc.agreed inc.proto = true)
    (iss_una : row.send.iss.val ≤ row.send.una.val)
    (una_max : row.send.una.val ≤ row.send.max.val) :
    row.send.iss.val < row.send.una.val := by
  have acknowledged : (sndState inc.agreed inc.proto).synAcked = true :=
    ((Bool.and_eq_true _ _).mp live).2
  have emitted : row.send.iss.val < row.send.max.val := by
    by_contra absent
    have same : row.send.max.val = row.send.iss.val := by omega
    have empty := (matching.unsent_syn_no_syns four same).1
    have notAcknowledged := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto empty
    rw [notAcknowledged] at acknowledged
    cases acknowledged
  have synced := (matching.snd_sync four emitted).2.2.2.1
  exact of_decide_eq_true (synced.symm.trans acknowledged)

end TcpLayerTopTimersBurstHost
