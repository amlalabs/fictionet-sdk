import FictionetLayerTcp
import Pool
import RttProofs
import TcpLayer.Lemmas.User
import TcpProtoSpec
import TcpSegmentRfc
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import TcpSerialEquivalence

/-! # Tier-1 TCP RFC proofs against `TcpProtoSpec` (Gaps 1–6)

Formally proves Tier-1 Gaps 1–6 of `layers/tcp` directly against `TcpProtoSpec`,
`TcpProtoSpec.Endpoint`, and `TcpProtoSpec.Lookup`:

1. `r1_r2_thresholds_rfc` (RFC 9293 §3.8.3 MUST-20..23, §3.8.6.1 MUST-37,
   `R1Ok`, `R2Ok`, `TimeoutCloseOk`): R1/R2 retransmission thresholds, answered
   zero-window probe exemption, default SYN R2 ≥ 180,000 ms, and R1/R2 controls.
2. `karn_rtt_rfc` (RFC 6298 §3, RFC 9293 MUST-18, `RttSamplesOk`): Karn's
   non-Timestamp RTT tracking (`sent_karn`, `sample_karn`, `sample_from_ack`).
3. `ip_fields_rfc` (RFC 9293 MUST-48/49, RFC 1122 §3.2.1.7, `IpFieldsOk`):
   per-connection TOS/Diffserv, non-zero Hop Limit/TTL validation, and IP send
   descriptors (`send_of_with`).
4. `upward_reports_and_urgent_rfc` (RFC 9293 MUST-12/30/31/32/33/47,
   `CloseReportOk`, `UrgentReportOk`, `SendUrgentOk`, `IcmpOk`): zero-cost
   `Takes::pull` fast path, `take_report` delivery/clearing, `after_ack` and
   `close` close reports, `note_urgent`, `send_written_urgent` + `outgoing` URG
   framing, and `icmp_error` soft-error reporting.
5. `host_open_collision_rfc` (RFC 9293 §3.9.1.1 MUST-41/42, RFC 793 §2.7,
   `HostOpenOk`): passive OPEN port/binding conflict checks (allowing `LISTEN`
   beside `SYN-SENT`/`SYN-RECEIVED`) and active OPEN 4-tuple collision checks.
6. `challenge_ack_and_tw_reopen_rfc` (RFC 5961 §7, RFC 6191 §2, RFC 9293
   §3.6.1 MAY-2, `ChallengeOk`, `ReopenOk`, `ReopenIsnOk`): per-second
   challenge-ACK throttling, TIME-WAIT SYN reuse predicate, `SynReceived` RST
   rollback to saved TIME-WAIT state, and `plan_row` monotonic reopen ISN guard. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

/-- The octets at SND.UNA first sent as a persist probe: one when the
recorded probe position is SND.UNA, else none. -/
def probeOctets (inc : conn.Incarnation) : Nat :=
  if inc.retrans.probe_at = inc.send.una then 1 else 0

/-- `conn.Incarnation.flight_beyond_probe`: something in flight beyond the
octet at SND.UNA first sent as a persist probe. -/
def flightBeyondProbe (inc : conn.Incarnation) : Bool :=
  decide (probeOctets inc < inc.send.max.val - inc.send.una.val)

theorem flight_beyond_probe_ok (inc : conn.Incarnation) :
    conn.Incarnation.flight_beyond_probe inc = ok (flightBeyondProbe inc) := by
  have hs : (core.num.U64.saturating_sub inc.send.max inc.send.una).val =
      inc.send.max.val - inc.send.una.val := by
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
    have ha := inc.send.max.hBounds
    simp only [UScalar.val, BitVec.toNat_ofNat] at *
    simp only [UScalarTy.numBits] at *
    omega
  unfold conn.Incarnation.flight_beyond_probe flightBeyondProbe probeOctets seq.sub0
  by_cases hp : inc.retrans.probe_at = inc.send.una <;> simp only [hp, ↓reduceIte, bind_ok] <;>
    congr 1 <;> apply decide_eq_decide.mpr <;> rw [gt_iff_lt, UScalar.lt_equiv, hs] <;> rfl

/-- The end of transmitted data excludes a sent FIN's sequence number. -/
def eceDataEnd (send : conn.Sending) : U64 :=
  match send.fin with
  | .Sent _ => core.num.U64.saturating_sub send.max 1#u64
  | _ => send.max

/-- The retransmission deadline ends ECN pacing and records the current data end. -/
def releasedEcn {B E : Type} (row : conn.Conn B E) : conn.EcnState :=
  { row.ecn with timer_hold := false, reduced_until := eceDataEnd row.send }

theorem eceDataEnd_read (send : conn.Sending) :
    conn.Sending.data_end send = ok (eceDataEnd send) := by
  unfold conn.Sending.data_end eceDataEnd
  cases send.fin <;> simp [bind_ok]

theorem eceDataEnd_congr {a b : conn.Sending} (hf : a.fin = b.fin) (hm : a.max = b.max) :
    eceDataEnd a = eceDataEnd b := by
  simp only [eceDataEnd, hf, hm]

theorem eceDataEnd_le_max (send : conn.Sending) : (eceDataEnd send).val ≤ send.max.val := by
  unfold eceDataEnd
  cases send.fin with
  | None | Queued => exact Nat.le_refl _
  | Sent => rw [RttProofs.saturating_sub_u64_val]; exact Nat.sub_le _ _

theorem eceDataEnd_val_congr {a b : conn.Sending} (hf : a.fin = b.fin) (hm : a.max = b.max) :
    (eceDataEnd a).val = (eceDataEnd b).val := by
  rw [eceDataEnd_congr hf hm]

/-- With no FIN sent the data end is SND.MAX. -/
theorem eceDataEnd_of_not_sent {send : conn.Sending} (h : ∀ x, send.fin ≠ conn.Fin.Sent x) :
    eceDataEnd send = send.max := by
  unfold eceDataEnd
  cases hf : send.fin with
  | None | Queued => rfl
  | Sent x => exact absurd hf (h x)

theorem eceDataEnd_of_fin_none {send : conn.Sending} (h : send.fin = conn.Fin.None) :
    eceDataEnd send = send.max :=
  eceDataEnd_of_not_sent (fun x hx => by rw [h] at hx; cases hx)

theorem eceDataEnd_of_fin_queued {send : conn.Sending} (h : send.fin = conn.Fin.Queued) :
    eceDataEnd send = send.max :=
  eceDataEnd_of_not_sent (fun x hx => by rw [h] at hx; cases hx)

/-- With a FIN sent the data end is one below SND.MAX. -/
theorem eceDataEnd_val_of_sent {send : conn.Sending} {x : U64} (h : send.fin = conn.Fin.Sent x) :
    (eceDataEnd send).val = send.max.val - 1 := by
  unfold eceDataEnd
  simp only [h]
  rw [RttProofs.saturating_sub_u64_val]
  all_goals rfl

/-- A waiting retry covers the transmitted end or the pending SYN. -/
def waitingFirstReducedUntil (send : conn.Sending) (syn : Bool) : U64 :=
  if syn then
    if send.max = send.iss then core.num.U64.saturating_add send.iss 1#u64 else send.max
  else send.max

theorem waiting_first_ecn_read (send : conn.Sending) (syn : Bool) :
    (if syn then
      if send.max = send.iss then ok (core.num.U64.saturating_add send.iss 1#u64)
      else ok send.max
    else ok send.max) = ok (waitingFirstReducedUntil send syn) := by
  cases syn <;> by_cases unsent : send.max = send.iss <;> simp [waitingFirstReducedUntil, unsent]

/-- The reduction marker can cover a pending SYN before it occupies sequence space. -/
def ecnReductionCeiling (send : conn.Sending) : Nat :=
  max send.max.val (send.iss.val + 1)

theorem ecnReductionCeiling_eq_max {send : conn.Sending} (sent : send.iss.val < send.max.val) :
    ecnReductionCeiling send = send.max.val :=
  Nat.max_eq_left sent

theorem ecnReductionCeiling_mono {a b : conn.Sending}
    (iss : a.iss = b.iss) (sendMax : a.max.val ≤ b.max.val) :
    ecnReductionCeiling a ≤ ecnReductionCeiling b := by
  unfold ecnReductionCeiling
  rw [iss]
  exact max_le_max_right _ sendMax

theorem ecnReductionCeiling_congr {a b : conn.Sending}
    (iss : a.iss = b.iss) (sendMax : a.max = b.max) :
    ecnReductionCeiling a = ecnReductionCeiling b := by
  simp only [ecnReductionCeiling, iss, sendMax]

theorem waitingFirstReducedUntil_le_ceiling (send : conn.Sending) (syn : Bool) :
    (waitingFirstReducedUntil send syn).val ≤ ecnReductionCeiling send := by
  unfold waitingFirstReducedUntil ecnReductionCeiling
  split
  · split
    · rw [core.num.U64.saturating_add_val_eq]
      exact (Nat.min_le_right _ _).trans (Nat.le_max_right _ _)
    · exact Nat.le_max_left _ _
  · exact Nat.le_max_left _ _

open TcpLayerUser (connSynTimestampOffer syn_timestamp_offer_readback)

/-! ## Basic Aeneas and arithmetic helpers -/

private theorem ok_ne_vis {α : Type} (y : α) (e) (k) :
    (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_ne_div {α : Type} (y : α) :
    (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_inj {α : Type} {a b : α} (h : (Result.ok a : Result α) = Result.ok b) : a = b := by
  have := congrArg Result.match h
  simpa using this

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = Result.ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = Result.ok b) : ∃ a, x = Result.ok a ∧ f a = Result.ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok b := h
    rw [bind_vis] at h'; exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok b := h
    rw [bind_div] at h'; exact absurd h'.symm (ok_ne_div _)

private theorem sub_ok_val {ty : UScalarTy} {a b c : UScalar ty} (h : a - b = ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

private theorem add_ok_val {ty : UScalarTy} {a b c : UScalar ty} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem sat_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

private theorem sub0_eq (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val :=
  ⟨core.num.U64.saturating_sub a b, rfl, sat_sub_val a b⟩

private theorem wire_eq (x : U64) :
    ∃ w : U32, seq.wire x = ok w ∧ w.val = x.val % 4294967296 := by
  refine ⟨UScalar.cast .U32 (x &&& 4294967295#u64), ?_, ?_⟩
  · unfold seq.wire; simp [lift]
  · rw [UScalar.cast_val_eq, UScalar.val_and]
    have hmask : (4294967295#u64 : U64).val = 2 ^ 32 - 1 := rfl
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem min64_eq (a b : U64) :
    ∃ m : U64, seq.min64 a b = ok m ∧ m.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hv : a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩
  · have hv : ¬ (a.val < b.val) := h
    exact ⟨b, by simp [h], by omega⟩

private theorem lt32_eq (s t : U32) :
    seq.lt32 s t = ok (TcpProtoSpec.lt32 (UInt32.ofNat s.val) (UInt32.ofNat t.val)) := by
  unfold seq.lt32
  simp only [lift, bind_ok]
  congr 1
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  have hs := s.hBounds
  have ht := t.hBounds
  have hsv : (UInt32.ofNat s.val).toNat = s.val := UInt32.toNat_ofNat_of_lt' (by simpa using hs)
  have htv : (UInt32.ofNat t.val).toNat = t.val := UInt32.toNat_ofNat_of_lt' (by simpa using ht)
  have hd := UInt32.toNat_sub (UInt32.ofNat t.val) (UInt32.ofNat s.val)
  rw [hsv, htv] at hd
  have hdv : (core.num.U32.wrapping_sub t s).val = (2 ^ 32 - s.val + t.val) % 2 ^ 32 := by
    change (t.bv - s.bv).toNat = _
    rw [BitVec.toNat_sub]
    rfl
  simp only [TcpProtoSpec.Before.lt32, hd, ← hdv]
  have h1 : (0#u32 < core.num.U32.wrapping_sub t s) ↔
      0 < (core.num.U32.wrapping_sub t s).val := by
    constructor <;> intro h <;> scalar_tac
  have h2 : (core.num.U32.wrapping_sub t s < 2147483648#u32) ↔
      (core.num.U32.wrapping_sub t s).val < 2 ^ 31 := by
    constructor <;> intro h <;> scalar_tac
  rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2]

private theorem has_bit (f m : U8) (k : Nat) (hm : m.val = 2 ^ k) :
    arrive.has f m = ok (f.val.testBit k) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  congr 1
  cases hb : f.val.testBit k
  · have hv : (f &&& m).val = 0 := by
      rw [UScalar.val_and, hm, Nat.and_two_pow, hb]; simp
    have h0 : f &&& m = 0#u8 := UScalar.eq_of_val_eq hv
    simp [h0]
  · have hne : f &&& m ≠ 0#u8 := by
      intro h0
      have h0v : (f &&& m).val = 0 := by rw [h0]; rfl
      rw [UScalar.val_and, hm, Nat.and_two_pow, hb] at h0v
      simp only [Bool.toNat_true, one_mul] at h0v
      exact absurd h0v (Nat.ne_of_gt (Nat.two_pow_pos k))
    simp [hne]

private theorem has_rst (f : U8) : arrive.has f arrive.RST = ok (TcpProtoSpec.Flags.ofNat f.val).rst :=
  has_bit f _ 2 (by simp [arrive.RST])

private theorem has_syn (f : U8) : arrive.has f arrive.SYN = ok (TcpProtoSpec.Flags.ofNat f.val).syn :=
  has_bit f _ 1 (by simp [arrive.SYN])

private theorem has_fin (f : U8) : arrive.has f arrive.FIN = ok (TcpProtoSpec.Flags.ofNat f.val).fin :=
  has_bit f _ 0 (by simp [arrive.FIN])

private theorem has_ack (f : U8) : arrive.has f arrive.ACK = ok (TcpProtoSpec.Flags.ofNat f.val).ack :=
  has_bit f _ 4 (by simp [arrive.ACK])

theorem refresh_cold_mask_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation.cold_mask := mask } := by
  have hex : ∃ d, conn.Conn.refresh_cold_mask iR iM eR eM c = ok d := by
    unfold conn.Conn.refresh_cold_mask
    have mkMatch : ∀ {α β : Type} (r : Result α) (f : α → Result β),
        (∃ a, r = ok a ∧ ∃ d, f a = ok d) → ∃ d, (r >>= f) = ok d := by
      rintro α β r f ⟨a, ha, d, hd⟩
      refine ⟨d, ?_⟩
      rw [ha]
      simpa [Bind.bind, bind_ok] using hd
    apply mkMatch
    · refine ⟨(c.incarnation.congestion.recovery, match c.incarnation.congestion.recovery with | .Fast => true | _ => false),
        by cases c.incarnation.congestion.recovery <;> rfl, ?_⟩
      have htimeout : (match c.incarnation.congestion.recovery with
          | .None => ok false
          | .Fast => ok false
          | .Timeout => ok true : Result Bool) =
          ok (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
        cases c.incarnation.congestion.recovery <;> rfl
      apply mkMatch
      · refine ⟨_, htimeout, ?_⟩
        apply mkMatch
        · refine ⟨(c.settings.hop_limit, c.settings.hop_limit.isSome), by cases c.settings.hop_limit <;> rfl, ?_⟩
          apply mkMatch
          · refine ⟨(c.incarnation.ecn.enabled, match c.incarnation.ecn.enabled with | .Off => false | .On => true),
              by cases c.incarnation.ecn.enabled <;> rfl, ?_⟩
            apply mkMatch
            · refine ⟨(c.incarnation.agreed.ecn, match c.incarnation.agreed.ecn with | .Off => false | .On => true),
                by cases c.incarnation.agreed.ecn <;> rfl, ?_⟩
              apply mkMatch
              · refine ⟨(c.incarnation.state, match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false),
                  by cases c.incarnation.state <;> rfl, ?_⟩
                apply mkMatch
                · refine ⟨(c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .Off => false | .On => true),
                    by cases c.incarnation.agreed.stamps <;> rfl, ?_⟩
                  apply mkMatch
                  · refine ⟨(c.settings.algorithm, match c.settings.algorithm with | .Reno => true | .Cubic => false),
                      by cases c.settings.algorithm <;> rfl, ?_⟩
                    apply mkMatch
                    · refine ⟨match c.incarnation.agreed.ecn with | .Off => false | .On => true,
                        by cases c.incarnation.agreed.ecn <;> rfl, ?_⟩
                      apply mkMatch
                      · refine ⟨match c.settings.algorithm with | .Reno => true | .Cubic => false,
                          by cases c.settings.algorithm <;> rfl, ?_⟩
                        simp only [lift, bind_ok]
                        obtain ⟨y, hy, _⟩ := ok_of_spec
                          (UScalar.ShiftLeft_IScalar_spec _ 1#i32 (UScalar.size .U8) (by decide) (by decide) rfl)
                        rw [hy, bind_ok]
                        exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hex
  have hmask : ∃ mask : U8, d = { c with incarnation.cold_mask := mask } := by
    unfold conn.Conn.refresh_cold_mask at hd
    obtain ⟨⟨r, _⟩, hr, hd⟩ := bind_ok_inv hd
    have hr_eq : r = c.incarnation.congestion.recovery := by
      cases hx : c.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
    subst hr_eq
    obtain ⟨_, _, hd⟩ := bind_ok_inv hd
    obtain ⟨⟨o, b⟩, ho, hd⟩ := bind_ok_inv hd
    have ho_eq : o = c.settings.hop_limit := by
      cases hx : c.settings.hop_limit <;> rw [hx] at ho <;> exact (Prod.mk.inj (ok_inj ho)).1.symm
    subst ho_eq
    obtain ⟨⟨e, b1⟩, he, hd⟩ := bind_ok_inv hd
    have he_eq : e = c.incarnation.ecn.enabled := by
      cases hx : c.incarnation.ecn.enabled <;> rw [hx] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
    subst he_eq
    obtain ⟨⟨e1, b2⟩, he1, hd⟩ := bind_ok_inv hd
    have he1_eq : e1 = c.incarnation.agreed.ecn := by
      cases hx : c.incarnation.agreed.ecn <;> rw [hx] at he1 <;> exact (Prod.mk.inj (ok_inj he1)).1.symm
    subst he1_eq
    obtain ⟨⟨s, _⟩, hs, hd⟩ := bind_ok_inv hd
    have hs_eq : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> rw [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
    subst hs_eq
    obtain ⟨⟨s1, _⟩, hs1, hd⟩ := bind_ok_inv hd
    have hs1_eq : s1 = c.incarnation.agreed.stamps := by
      cases hx : c.incarnation.agreed.stamps <;> rw [hx] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
    subst hs1_eq
    obtain ⟨⟨a, b3⟩, ha, hd⟩ := bind_ok_inv hd
    have ha_eq : a = c.settings.algorithm := by
      cases hx : c.settings.algorithm <;> rw [hx] at ha <;> exact (Prod.mk.inj (ok_inj ha)).1.symm
    subst ha_eq
    obtain ⟨b4, -, hd⟩ := bind_ok_inv hd
    obtain ⟨b5, -, hd⟩ := bind_ok_inv hd
    simp only [lift, bind_ok] at hd
    obtain ⟨i2, -, hd⟩ := bind_ok_inv hd
    exact ⟨_, (ok_inj hd).symm⟩
  obtain ⟨mask, rfl⟩ := hmask
  exact ⟨mask, hd⟩

/-- `hold_fin`'s scan over the held runs of the row `c`, from index `i` (the
translated loop takes the row's fields one by one). -/
abbrev holdFinLoop {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) (i : Usize) : Result (conn.Conn B E) :=
  arrive.Conn.hold_fin_loop iR iM eR eM c.incarnation.state
      c.incarnation.ack_owed c.incarnation.idle c.incarnation.resend
      c.incarnation.keep_alive_owed c.incarnation.ts_recent
      c.incarnation.cold_mask c.incarnation.has_rx_ack_window
      c.incarnation.last_rx_ack_window c.incarnation.last_ack_sent
      c.incarnation.last_send c.incarnation.ends
      c.incarnation.tx_base_sum c.incarnation.tx_max_len
      c.incarnation.agreed c.incarnation.timers c.incarnation.send
      c.incarnation.recv.next c.incarnation.recv.edge
      c.incarnation.recv.irs c.incarnation.recv.urgent
      c.incarnation.recv.unacknowledged c.incarnation.recv.fin
      c.incarnation.congestion c.incarnation.rtt c.incarnation.min_rtt_sample
      c.incarnation.rtt_config c.incarnation.opened c.incarnation.isn
      c.incarnation.probes_unanswered c.incarnation.probe_answered c.incarnation.tw_at_far
      c.incarnation.last_heard c.incarnation.keep_alive_from c.incarnation.last_keep_alive
      c.incarnation.outstanding_since c.incarnation.keep_alive_at
      c.incarnation.user_timeout_at c.incarnation.soft_error
      c.incarnation.retrans c.incarnation.karn c.incarnation.challenge
      c.incarnation.ecn c.incarnation.send_cold
      c.incarnation.recv_cold.consumed
      c.incarnation.recv_cold.urgent_signaled
      c.incarnation.recv_cold.early_last
      c.incarnation.recv_cold.ts_recent_at
      c.incarnation.recv_cold.sack_recent
      c.incarnation.recv_cold.sack_recent_len
      c.incarnation.recv_cold.early_fin c.incarnation.cc
      c.incarnation.isn_chosen_at c.recovery_exit c.settings c.owes c.changed
      c.now c.bound c.reset c.generation c.reports c.reopen
      c.sacked c.send_buffer c.recv_buffer c.early at_ i

/-- The scan's outcomes, by shape: the row unchanged; the FIN kept at `at_`
with the run table rewritten and cut after the run that reaches it; or the
runs from the first one reaching `at_` dropped, no FIN kept and the cold
summary refreshed. -/
private theorem hold_fin_loop_cases {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∀ (fuel : Nat) (i : Usize) (c' : conn.Conn B E), c.early.len.val - i.val ≤ fuel →
      holdFinLoop iR iM eR eM c at_ i = ok c' →
      c' = c ∨
        (∃ (tbl : E) (n : Usize),
          c' = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n } ∧
          0 < n.val ∧ n.val ≤ c.early.len.val) ∨
        ∃ (n : Usize) (mask : U8),
          conn.Conn.refresh_cold_mask iR iM eR eM
            { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := n } = ok c' ∧
          c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := n } ∧
          n.val < c.early.len.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro i c' left run
    have done : ¬ i < c.early.len := fun h => by
      have : i.val < c.early.len.val := h
      omega
    unfold holdFinLoop arrive.Conn.hold_fin_loop at run
    rw [ite_eq_right done] at run
    exact Or.inl (ok_inj run).symm
  | succ fuel ih =>
    intro i c' left run
    unfold holdFinLoop arrive.Conn.hold_fin_loop at run
    by_cases live : i < c.early.len
    · rw [ite_eq_left live] at run
      have below : i.val < c.early.len.val := live
      obtain ⟨_, -, run⟩ := bind_ok_inv run
      obtain ⟨r, -, run⟩ := bind_ok_inv run
      by_cases reach : r.end >= at_
      · rw [ite_eq_left reach] at run
        by_cases starts : r.start < at_
        · rw [ite_eq_left starts] at run
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
          obtain ⟨j, step, run⟩ := bind_ok_inv run
          have next : j.val = i.val + 1 := add_ok_val step
          exact Or.inr (Or.inl ⟨_, j, (ok_inj run).symm, by omega, by omega⟩)
        · rw [ite_eq_right starts] at run
          have run' : conn.Conn.refresh_cold_mask iR iM eR eM
              { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := i } = ok c' := run
          obtain ⟨mask, refreshed⟩ := refresh_cold_mask_eq iR iM eR eM
            { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := i }
          have same := run'
          rw [refreshed] at same
          exact Or.inr (Or.inr ⟨i, mask, run', (ok_inj same).symm, below⟩)
      · rw [ite_eq_right reach] at run
        obtain ⟨j, step, run⟩ := bind_ok_inv run
        have next : j.val = i.val + 1 := add_ok_val step
        exact ih j c' (by omega) run
    · rw [ite_eq_right live] at run
      exact Or.inl (ok_inj run).symm

/-- The scan read exactly, from index `i` with every earlier active run
ending below the FIN: the row unchanged when no active run reaches `at_`;
else, at the first active run `run` reaching it, either that run starts
below `at_` and is cut at it (the FIN kept, the later runs dropped), or it
starts at or after `at_` and it and the later runs are dropped (no FIN kept,
the cold summary refreshed). -/
private theorem hold_fin_loop_exact {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (at_ : U64)
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length) :
    ∀ (fuel : Nat) (i : Usize), c.early.len.val - i.val ≤ fuel →
      (∀ k (h : k < (lwE.view c.early.rows).length), k < i.val →
        ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) →
      ∃ c', holdFinLoop iR iM eR eM c at_ i = ok c' ∧
        ((c' = c ∧ ∀ k (h : k < (lwE.view c.early.rows).length), k < c.early.len.val →
            ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) ∨
          ∃ (index : Usize) (run : assemble.Run),
            index.val < c.early.len.val ∧ (lwE.view c.early.rows).val[index.val]? = some run ∧
            at_.val ≤ run.end.val ∧
            (∀ k (h : k < (lwE.view c.early.rows).length), k < index.val →
              ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) ∧
            ((run.start.val < at_.val ∧ ∃ (tbl : E) (n : Usize), n.val = index.val + 1 ∧
                (lwE.view tbl).val =
                  (lwE.view c.early.rows).val.set index.val { run with «end» := at_ } ∧
                c' = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n }) ∨
              (at_.val ≤ run.start.val ∧ ∃ mask : U8,
                conn.Conn.refresh_cold_mask iR iM eR eM
                  { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := index } =
                    ok c' ∧
                c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := index }))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i left before
    have done : ¬ i < c.early.len := fun h => by
      have : i.val < c.early.len.val := h
      omega
    refine ⟨c, ?_, Or.inl ⟨rfl, fun k h hk => before k h (by omega)⟩⟩
    unfold holdFinLoop arrive.Conn.hold_fin_loop
    rw [ite_eq_right done]
  | succ fuel ih =>
    intro i left before
    by_cases live : i < c.early.len
    · have below : i.val < c.early.len.val := live
      obtain ⟨r, hr, selected⟩ := ok_of_spec
        (Slice.index_usize_spec (lwE.view c.early.rows) i (by omega))
      have hget : (lwE.view c.early.rows).val[i.val]? = some r := by
        rw [selected]
        exact List.getElem?_eq_getElem _
      have bound := c.early.len.hBounds
      have one : (1#usize : Usize).val = 1 := rfl
      obtain ⟨j, step, index⟩ := ok_of_spec
        (UScalar.add_spec (x := i) (y := 1#usize) (by
          rw [UScalar.max_def]
          omega))
      by_cases reach : r.end >= at_
      · have reach' : at_.val ≤ r.end.val := reach
        by_cases starts : r.start < at_
        · have starts' : r.start.val < at_.val := starts
          obtain ⟨back, hmut, hback⟩ := lwE.as_mut c.early.rows
          refine ⟨{ c with incarnation.recv_cold.early_fin := at_, early.rows := back (Slice.set (lwE.view c.early.rows) i { r with «end» := at_ }), early.len := j }, ?_,
            Or.inr ⟨i, r, below, hget, reach', before, Or.inl ⟨starts',
              back (Slice.set (lwE.view c.early.rows) i { r with «end» := at_ }), j, index, ?_, rfl⟩⟩⟩
          · unfold holdFinLoop arrive.Conn.hold_fin_loop
            simp only [live, reach, starts, ↓reduceIte, lwE.as_ref, bind_ok, hr, hmut,
              uncurry_apply_pair, Slice.index_mut_usize, bind_tc_ok, step]
          · rw [hback _ (Slice.set_length _ _ _), Slice.set_val_eq]
        · have starts' : at_.val ≤ r.start.val := by
            have : ¬ r.start.val < at_.val := starts
            omega
          obtain ⟨mask, refreshed⟩ := refresh_cold_mask_eq iR iM eR eM
            { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := i }
          refine ⟨_, ?_, Or.inr ⟨i, r, below, hget, reach', before, Or.inr ⟨starts', mask,
            refreshed, rfl⟩⟩⟩
          unfold holdFinLoop arrive.Conn.hold_fin_loop
          simp only [live, reach, starts, ↓reduceIte, lwE.as_ref, bind_ok, hr]
          exact refreshed
      · have short : r.end.val < at_.val := by
          have : ¬ at_.val ≤ r.end.val := reach
          omega
        obtain ⟨c', run, cases⟩ := ih j (by omega) (by
          intro k h hk
          by_cases earlier : k < i.val
          · exact before k h earlier
          · have same : k = i.val := by omega
            subst same
            rw [← selected]
            exact short)
        refine ⟨c', ?_, cases⟩
        unfold holdFinLoop arrive.Conn.hold_fin_loop
        simp only [live, reach, ↓reduceIte, lwE.as_ref, bind_ok, hr, step]
        exact run
    · have done : ¬ i.val < c.early.len.val := live
      refine ⟨c, ?_, Or.inl ⟨rfl, fun k h hk => before k h (by omega)⟩⟩
      unfold holdFinLoop arrive.Conn.hold_fin_loop
      rw [ite_eq_right live]

/-- `hold_fin`'s outcomes, by shape: the row unchanged; the FIN kept at `at_`
with the run table rewritten and cut to `n` runs; or held runs dropped down
to `n`, no FIN kept and the cold summary refreshed. -/
theorem hold_fin_cases {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (at_ : U64)
    (run : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c') :
    c' = c ∨
      (∃ (tbl : E) (n : Usize),
        c' = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n } ∧
        0 < n.val ∧ n.val ≤ c.early.len.val) ∨
      ∃ (n : Usize) (mask : U8),
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := n } = ok c' ∧
        c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := n } ∧
        n.val < c.early.len.val := by
  unfold arrive.Conn.hold_fin at run
  split at run
  · exact Or.inl (ok_inj run).symm
  · exact hold_fin_loop_cases iR iM eR eM c at_ c.early.len.val 0#usize c' (Nat.sub_le _ _) run

theorem hold_fin_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (at_ : U64)
    (run : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c') :
    ∃ mask rc tbl len, c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold := rc, early.rows := tbl, early.len := len } := by
  rcases hold_fin_cases iR iM eR eM c c' at_ run with rfl | ⟨tbl, n, rfl, _, _⟩ |
    ⟨n, mask, -, rfl, _⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, tbl, n, rfl⟩
  · exact ⟨mask, _, _, n, rfl⟩

/-- Receiving a FIN at or after the active marker leaves the earlier marker
and its run table in place. -/
theorem hold_fin_keeps_earlier {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64)
    (pending : c.recv.next ≤ c.recv_cold.early_fin) (earlier : c.recv_cold.early_fin ≤ at_) :
    arrive.Conn.hold_fin iR iM eR eM c at_ = ok c := by
  unfold arrive.Conn.hold_fin
  change (c.incarnation.recv.next ≤ c.incarnation.recv_cold.early_fin) at pending
  change (c.incarnation.recv_cold.early_fin ≤ at_) at earlier
  simp [pending, earlier]

#print axioms hold_fin_keeps_earlier

/-- `hold_fin` succeeds whenever the run table's length fits its storage,
and keeps the state. -/
theorem hold_fin_returns {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (at_ : U64)
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length) :
    ∃ next, arrive.Conn.hold_fin bR bM eR eM c at_ = ok next ∧ next.state = c.state := by
  unfold arrive.Conn.hold_fin
  split
  · exact ⟨_, rfl, rfl⟩
  · obtain ⟨c', run, cases⟩ := hold_fin_loop_exact bR bM lwE c at_ fits c.early.len.val 0#usize
      (Nat.sub_le _ _) (fun k _ hk => by have zero : (0#usize : Usize).val = 0 := rfl; omega)
    refine ⟨c', run, ?_⟩
    rcases cases with ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ <;> rfl

/-- **`hold_fin` read exactly.** A FIN at `at_` at or below RCV.NXT, at or past
the window's edge, at or after a kept FIN, or past every active held run
leaves the row unchanged. Otherwise, at the first active run `run` that
reaches `at_` (every earlier one ends below it): when `run` starts below
`at_`, it is cut at `at_`, the later runs dropped and the FIN kept at `at_`;
when it starts at or after `at_`, it and the later runs are dropped, no FIN
is kept (`FAR`) and the cold summary is refreshed. -/
theorem hold_fin_exact {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (at_ : U64)
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length) :
    ∃ final, arrive.Conn.hold_fin iR iM eR eM c at_ = ok final ∧
      ((final = c ∧
          (at_.val ≤ c.incarnation.recv.next.val ∨ c.incarnation.recv.edge.val ≤ at_.val ∨
            (c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧
              c.incarnation.recv_cold.early_fin.val ≤ at_.val) ∨
            ∀ k (h : k < (lwE.view c.early.rows).length), k < c.early.len.val →
              ((lwE.view c.early.rows).val[k]'h).end.val < at_.val)) ∨
        (c.incarnation.recv.next.val < at_.val ∧ at_.val < c.incarnation.recv.edge.val ∧
          ¬ (c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧
              c.incarnation.recv_cold.early_fin.val ≤ at_.val) ∧
          ∃ (index : Usize) (run : assemble.Run),
            index.val < c.early.len.val ∧ (lwE.view c.early.rows).val[index.val]? = some run ∧
            at_.val ≤ run.end.val ∧
            (∀ k (h : k < (lwE.view c.early.rows).length), k < index.val →
              ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) ∧
            ((run.start.val < at_.val ∧ ∃ (tbl : E) (n : Usize), n.val = index.val + 1 ∧
                (lwE.view tbl).val =
                  (lwE.view c.early.rows).val.set index.val { run with «end» := at_ } ∧
                final = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n }) ∨
              (at_.val ≤ run.start.val ∧ ∃ mask : U8,
                conn.Conn.refresh_cold_mask iR iM eR eM
                  { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := index } =
                    ok final ∧
                final = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := index })))) := by
  obtain ⟨final, run, _⟩ := hold_fin_returns iR iM lwE c at_ fits
  refine ⟨final, run, ?_⟩
  unfold arrive.Conn.hold_fin at run
  split at run
  · rename_i cond
    obtain rfl := ok_inj run
    left
    refine ⟨rfl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cond
    rcases cond with (low | high) | ⟨above, below⟩
    · exact Or.inl low
    · exact Or.inr (Or.inl high)
    · exact Or.inr (Or.inr (Or.inl ⟨above, below⟩))
  · rename_i cond
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at cond
    obtain ⟨⟨low, high⟩, notKept⟩ := cond
    have low' : c.incarnation.recv.next.val < at_.val := by
      have : ¬ at_.val ≤ c.incarnation.recv.next.val := low
      omega
    have high' : at_.val < c.incarnation.recv.edge.val := by
      have : ¬ c.incarnation.recv.edge.val ≤ at_.val := high
      omega
    have notKept' : ¬ (c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧
        c.incarnation.recv_cold.early_fin.val ≤ at_.val) := fun ⟨a, b⟩ => notKept ⟨a, b⟩
    obtain ⟨c', run', cases⟩ := hold_fin_loop_exact iR iM lwE c at_ fits c.early.len.val 0#usize
      (Nat.sub_le _ _) (fun k _ hk => by have zero : (0#usize : Usize).val = 0 := rfl; omega)
    have run'' : holdFinLoop iR iM eR eM c at_ 0#usize = ok final := run
    rw [run'] at run''
    obtain rfl := ok_inj run''
    rcases cases with ⟨same, absent⟩ | scanned
    · exact Or.inl ⟨same, Or.inr (Or.inr (Or.inr absent))⟩
    · exact Or.inr ⟨low', high', notKept', scanned⟩

#print axioms hold_fin_cases
#print axioms hold_fin_frame
#print axioms hold_fin_returns
#print axioms hold_fin_exact

/-- A successful cold-mask refresh changes only its summary byte. -/
theorem refresh_cold_mask_result {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (run : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    ∃ mask : U8, c' = { c with incarnation.cold_mask := mask } := by
  obtain ⟨mask, selected⟩ := refresh_cold_mask_eq iR iM eR eM c
  rw [selected] at run
  exact ⟨mask, (ok_inj run).symm⟩

private theorem refresh_has_report_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.refresh_has_report iR iM eR eM c =
      ok { c with reports :=
        { c.reports with pending :=
            ((((!(match c.reports.close with | .None => true | _ => false) ||
              c.reports.urgent) || c.reports.icmp.active) || c.reports.r1) ||
              decide (c.reports.abandoned > 0#u64)) } } := by
  unfold conn.Conn.refresh_has_report
  cases c.reports.close <;> simp

private theorem timers_settle_eq (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } := by
  unfold conn.Timers.settle
  obtain ⟨m1, hm1, _⟩ := min64_eq t.retransmit t.persist
  obtain ⟨m2, hm2, _⟩ := min64_eq t.time_wait t.ack
  obtain ⟨m3, hm3, _⟩ := min64_eq m1 m2
  obtain ⟨m4, hm4, _⟩ := min64_eq m3 t.idle
  rw [hm1, bind_ok, hm2, bind_ok, hm3, bind_ok, hm4, bind_ok]
  exact ⟨m4, rfl⟩

private theorem same_ends_iff (a b : conn.Ends) :
    ∃ r : Bool, same_ends a b = ok r ∧ (r = true ↔ a = b) := by
  unfold same_ends
  cases a with
  | mk na lpa rpa =>
    cases b with
    | mk nb lpb rpb =>
      by_cases hlp : lpa = lpb
      · by_cases hrp : rpa = rpb
        · subst hlp; subst hrp
          simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          cases na with
          | V4 s1 d1 =>
            cases nb with
            | V4 s2 d2 =>
              refine ⟨decide (s1 = s2) && decide (d1 = d2), rfl, ?_⟩
              simp [conn.Ends.mk.injEq, fictionet_proto_tcp.segment.Network.V4.injEq]
            | V6 s2 d2 =>
              exact ⟨false, rfl, by simp⟩
          | V6 s1 d1 =>
            cases nb with
            | V4 s2 d2 =>
              exact ⟨false, rfl, by simp⟩
            | V6 s2 d2 =>
              refine ⟨decide (s1 = s2) && decide (d1 = d2), rfl, ?_⟩
              simp [conn.Ends.mk.injEq, fictionet_proto_tcp.segment.Network.V6.injEq]
        · have hne : ((lpa != lpb) || (rpa != rpb)) = true := by
            have : (rpa != rpb) = true := by simp [hrp]
            rw [this, Bool.or_true]
          rw [ite_eq_left hne]
          refine ⟨false, rfl, by simp [hrp]⟩
      · have hne : ((lpa != lpb) || (rpa != rpb)) = true := by
          have : (lpa != lpb) = true := by simp [hlp]
          rw [this, Bool.true_or]
        rw [ite_eq_left hne]
        refine ⟨false, rfl, by simp [hlp]⟩

/-! ## Gap 1: R1 / R2 retransmission thresholds & MUST-37 zero-window probe exemption -/

/-- RFC 9293 §3.8.3 MUST-23, SHLD-10 and §3.8.3 (c): the default SYN R2 threshold
is at least 3 minutes (180,000 ms). R1 counts at least three due
retransmission timeouts for the same data. Both data and SYN R2 add an
elapsed limit to that count. -/
theorem retrans_limits_default_rfc :
    180000 ≤ conn.RetransLimits.DEFAULT.r2_syn_ms.val ∧
    3 ≤ conn.R1_RETRANSMISSIONS.val ∧
    TcpProtoSpec.Threshold.lt
      (TcpProtoSpec.Threshold.timeouts conn.R1_RETRANSMISSIONS.val)
      (TcpProtoSpec.Threshold.elapsed conn.Settings.DEFAULT.r2_ms.val) ∧
    TcpProtoSpec.Threshold.lt
      (TcpProtoSpec.Threshold.timeouts conn.R1_RETRANSMISSIONS.val)
      (TcpProtoSpec.Threshold.elapsed conn.RetransLimits.DEFAULT.r2_syn_ms.val) := by
  simp only [conn.RetransLimits.DEFAULT, conn.R1_RETRANSMISSIONS,
    conn.MIN_R2_SYN_MS, TcpProtoSpec.Threshold.lt]
  decide

/-- RFC 9293 §3.8.3 MUST-20/21: `set_r2` configures R2 per connection (a time
limit of its own; R1 stays `R1_RETRANSMISSIONS`), and `take_negative_advice`
delivers/clears pending negative advice to IP. -/
theorem retrans_limits_control_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (ms : U64) :
    conn.Conn.set_r2 iR iM eR eM c ms =
      ok { c with settings.r2_ms := ms } ∧
    conn.Conn.take_negative_advice iR iM eR eM c =
      ok (c.incarnation.retrans.negative_advice_owed,
        { c with incarnation.retrans := { c.incarnation.retrans with negative_advice_owed := false } }) :=
  ⟨rfl, rfl⟩

/-- RFC 9293 §3.8.3 (MUST-20..23, `R1Ok`, `R2Ok`, `TimeoutCloseOk`), §3.6
(MUST-12), §3.9.1.8 (MUST-47), and §3.8.6.1 (MUST-37): on retransmission timer
expiry (`output.Conn.retransmit_timeout`):
- When the due timeout passes the R1 count (R2 greater than R1, §3.8.3 (c))
  and the elapsed R2 limit, using
  `r2_syn_ms` while the local SYN is unacknowledged, an unanswered stall closes
  (`Closed`), queues `CloseReport.Aborted` (`TcpProtoSpec.Report.aborted`) with
  `reports.pending = true`, and flushes send, receive, early, and SACK buffers.
- When it IS an answered zero-window probe (`send.window = 0 ∧ probe_answered =
  .Yes ∧ ¬syn`): MUST-37 keeps the connection open (`c'.incarnation.state = c.incarnation.state`).
- When the incremented timeout count reaches R1 in an unanswered stall, the
  handler sets `r1_advised = true`,
  `negative_advice_owed = true`, and if `reports.enabled = .On`, sets
  `reports.r1 = true ∧ reports.pending = true`
  (`TcpProtoSpec.Report.excessiveRetransmission`).
- Default SYN R2 is at least 3 minutes (180,000 ms, MUST-23), R1 is at least 3
  due retransmission timeouts (SHLD-10), and R2 additionally requires its
  elapsed limit. -/
theorem reopen_has_saved_eq (reopen : conn.ReopenState) :
    conn.ReopenState.has_saved reopen = ok reopen.saved.isSome := by
  unfold conn.ReopenState.has_saved
  cases reopen.saved <;> rfl

theorem restore_time_wait_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.restore_time_wait iR iM eR eM c = ok c')
    (present : c.reopen.saved.isSome = true) :
    c'.incarnation.state = .TimeWait ∧
    c'.incarnation.retrans.r1_advised = c.incarnation.retrans.r1_advised ∧
    c'.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
    c'.reports.r1 = c.reports.r1 ∧ c'.reports.pending = c.reports.pending ∧
    c.reopen.saved.map (fun saved => (saved.timers.time_wait, saved.tw_at_far)) =
      some (c'.incarnation.timers.time_wait, c'.incarnation.tw_at_far) := by
  cases selected : c.reopen.saved with
  | none => simp [selected] at present
  | some saved =>
    simp only [arrive.Conn.restore_time_wait, selected, ring.Ring.clear, assemble.Runs.clear,
      lift, bind_ok] at h
    split at h <;>
      (simp only [bind_ok, alive.Conn.settle_idle, lift] at h
       split at h <;>
         (simp only [bind_ok] at h
          obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM _
          rw [hmask, bind_ok] at h
          rw [← ok_inj h]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))

private theorem close_row_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM c = ok c') :
    c'.incarnation.state = .Closed ∧
    c'.incarnation.retrans = { c.incarnation.retrans with first_handoff := .None } ∧
    c'.reports = c.reports := by
  unfold arrive.Conn.close_row at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl⟩

theorem seq_reached_eq (a now : U64) :
    seq.reached a now = ok (decide (a.val ≤ now.val ∧ a.val < seq.FAR.val)) := by
  unfold seq.reached
  by_cases h1 : a.val ≤ now.val <;> by_cases h2 : a.val < seq.FAR.val <;>
    simp [h1, h2, UScalar.le_equiv, UScalar.lt_equiv]

theorem time_wait_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    ∃ b, conn.Conn.time_wait_due bR bM eR eM row now = ok b ∧
      (b = true ↔ row.incarnation.state = conn.State.TimeWait ∧
        ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
         (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
  unfold conn.Conn.time_wait_due
  cases hs : row.incarnation.state with
  | TimeWait =>
    simp only [bind_ok, ↓reduceIte, seq_reached_eq]
    by_cases h1 : row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val
    · refine ⟨true, by simp [h1], by simp [h1]⟩
    · refine ⟨(now = seq.FAR) && row.incarnation.tw_at_far, by simp [h1], ?_⟩
      simp [h1]
  | Closed | Listen | SynSent | SynReceived | Established
  | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    exact ⟨false, by simp, by simp⟩

/-- The saved TIME-WAIT state after applying its deadline at the current clock. -/
def restoredTimeWaitState (saved : conn.Incarnation) (now : U64) : conn.State :=
  if (saved.timers.time_wait.val ≤ now.val ∧ saved.timers.time_wait.val < seq.FAR.val) ∨
    (now = seq.FAR ∧ saved.tw_at_far = true) then .Closed else .TimeWait

theorem restore_time_wait_at_state {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64) (saved : conn.Incarnation)
    (present : c.reopen.saved = some saved)
    (run : arrive.Conn.restore_time_wait_at iR iM eR eM c now = ok c') :
    c'.incarnation.state = restoredTimeWaitState saved now := by
  unfold arrive.Conn.restore_time_wait_at at run
  obtain ⟨restored, restore, run⟩ := bind_ok_inv run
  obtain ⟨state, _, _, _, _, clock⟩ :=
    restore_time_wait_fields iR iM eR eM c restored restore (by simp [present])
  rw [present] at clock
  obtain ⟨deadline, atFar⟩ := Prod.mk.inj (Option.some.inj clock)
  obtain ⟨due, dueRun, dueIff⟩ := time_wait_due_spec iR iM eR eM restored now
  rw [state, ← deadline, ← atFar] at dueIff
  rw [dueRun, bind_ok] at run
  by_cases elapsed : due = true
  · rw [ite_eq_left elapsed] at run
    rw [(close_row_fields iR iM eR eM _ _ run).1, restoredTimeWaitState,
      ite_eq_left (dueIff.mp elapsed).2]
  · rw [ite_eq_right elapsed] at run
    rw [← ok_inj run, state, restoredTimeWaitState,
      ite_eq_right (fun deadline => elapsed (dueIff.mpr ⟨rfl, deadline⟩))]

/-- `keep_alive_due` updates only the keep-alive flag and its clock. -/
theorem keep_alive_due_update {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok after) :
    ∃ owed kaFrom,
      after = { row with incarnation := { row.incarnation with
        keep_alive_owed := owed, keep_alive_from := kaFrom } } := by
  unfold alive.Conn.keep_alive_due at run
  obtain ⟨⟨state, _⟩, test, run⟩ := bind_ok_inv run
  have same : state = row.incarnation.state := by
    cases hs : row.incarnation.state <;> rw [hs] at test <;>
      exact (Prod.mk.inj (ok_inj test)).1.symm
  simp only [uncurry_apply_pair] at run
  split at run
  · exact ⟨.Owed, row.incarnation.keep_alive_from, by rw [← ok_inj run, same]⟩
  · exact ⟨row.incarnation.keep_alive_owed, now, by rw [← ok_inj run, same]⟩

/-- Rearming idle updates only the timer bundle and the two idle deadlines. -/
theorem arm_idle_update {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E)
    (run : alive.Conn.arm_idle iR iM eR eM row = ok after) :
    ∃ timers keepAlive userTimeout,
      after = { row with incarnation := { row.incarnation with
        timers := timers, keep_alive_at := keepAlive, user_timeout_at := userTimeout } } := by
  unfold alive.Conn.arm_idle at run
  obtain ⟨⟨state, _⟩, test, run⟩ := bind_ok_inv run
  have same : state = row.incarnation.state := by
    cases hs : row.incarnation.state <;> rw [hs] at test <;>
      exact (Prod.mk.inj (ok_inj test)).1.symm
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨keepAlive, _, run⟩ := bind_ok_inv run
  obtain ⟨userTimeout, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨timers, _, run⟩ := bind_ok_inv run
  exact ⟨timers, keepAlive, userTimeout, by rw [← ok_inj run, same]⟩

theorem r1_r2_thresholds_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : output.Conn.retransmit_timeout iR iM eR eM c now = ok c') :
    let syn : Bool := decide (c.incarnation.send.una = c.incarnation.send.iss)
    let since : U64 :=
      if !syn && c.incarnation.send.window == 0#u64 then c.incarnation.retrans.probe_since else c.incarnation.retrans.retry_since
    let r2 : U64 := if syn then c.incarnation.retrans.r2_syn_ms else c.settings.r2_ms
    let elapsed : Nat := now.val - since.val
    let counted := core.num.U8.saturating_add c.incarnation.retrans.retransmissions 1#u8
    let zwpAnswered : Prop :=
      c.incarnation.send.window = 0#u64 ∧ c.incarnation.probe_answered = .Yes ∧ syn = false
    ((since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < counted.val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered) →
      (c.incarnation.state = .SynReceived ∧ c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true →
        c'.incarnation.state = .TimeWait ∨
          (c'.incarnation.state = .Closed ∧ c'.reports.close = .Normal ∧ c'.reports.pending = true)) ∧
      (c.incarnation.state = .SynReceived ∧ ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) ∧
        c.incarnation.opened = .Passive →
        c'.incarnation.state = .Listen) ∧
      (¬ (c.incarnation.state = .SynReceived ∧
          ((c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) ∨ c.incarnation.opened = .Passive)) →
        c'.incarnation.state = .Closed ∧
        c'.reports.close = .Aborted ∧
        c'.reports.pending = true ∧
        c'.send_buffer.len = 0#usize ∧
        c'.recv_buffer.len = 0#usize ∧
        c'.early.len = 0#usize ∧
        c'.sacked.len = 0#usize)) ∧
    (zwpAnswered → c'.incarnation.state = c.incarnation.state) ∧
    ((since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ counted.val ∧
        ¬ zwpAnswered) →
      c'.incarnation.retrans.r1_advised = true ∧
      c'.incarnation.retrans.negative_advice_owed = true ∧
      (c.incarnation.retrans.r1_advised = false → c.settings.reports = .On →
        c'.reports.r1 = true ∧ c'.reports.pending = true)) ∧
    (180000 ≤ conn.RetransLimits.DEFAULT.r2_syn_ms.val ∧
      3 ≤ conn.R1_RETRANSMISSIONS.val ∧
      TcpProtoSpec.Threshold.lt
        (TcpProtoSpec.Threshold.timeouts conn.R1_RETRANSMISSIONS.val)
        (TcpProtoSpec.Threshold.elapsed conn.RetransLimits.DEFAULT.r2_syn_ms.val)) := by
  dsimp only
  unfold output.Conn.retransmit_timeout at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have ⟨sameSend, sameRetrans, sameAnswer, sameState, sameReopen, sameOpened, sameReports, sameSettings⟩ :
      cleared.incarnation.send = c.incarnation.send ∧ cleared.incarnation.retrans = c.incarnation.retrans ∧
      cleared.incarnation.probe_answered = c.incarnation.probe_answered ∧ cleared.incarnation.state = c.incarnation.state ∧
      cleared.reopen = c.reopen ∧ cleared.incarnation.opened = c.incarnation.opened ∧ cleared.reports = c.reports ∧
      cleared.settings = c.settings := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [← sameSend, ← sameRetrans, ← sameAnswer, ← sameState, ← sameReopen,
    ← sameOpened, ← sameSettings]
  obtain ⟨since, hsince_eq, h⟩ := bind_ok_inv h
  have hsince_def : since =
      (if !(decide (cleared.incarnation.send.una = cleared.incarnation.send.iss)) && (cleared.incarnation.send.window == 0#u64)
       then cleared.incarnation.retrans.probe_since else cleared.incarnation.retrans.retry_since) := by
    by_cases hs : cleared.incarnation.send.una = cleared.incarnation.send.iss <;> by_cases hw : cleared.incarnation.send.window = 0#u64 <;>
      simp [hs, hw] at hsince_eq ⊢ <;> exact hsince_eq.symm
  obtain ⟨el, hel_eq, h⟩ := bind_ok_inv h
  have hel_val : el.val = now.val - since.val := by
    obtain ⟨r, hr, hrv⟩ := sub0_eq now since
    rw [hr] at hel_eq; rw [← ok_inj hel_eq, hrv]
  obtain ⟨⟨sett, r2⟩, hr2_eq, h⟩ := bind_ok_inv h
  have hr2_fields : sett = cleared.settings ∧
      r2 = (if decide (cleared.incarnation.send.una = cleared.incarnation.send.iss)
        then cleared.incarnation.retrans.r2_syn_ms else cleared.settings.r2_ms) := by
    by_cases hs : cleared.incarnation.send.una = cleared.incarnation.send.iss <;>
      simp [hs] at hr2_eq ⊢ <;> exact ⟨hr2_eq.1.symm, hr2_eq.2.symm⟩
  obtain ⟨rfl, hr2_def⟩ := hr2_fields
  simp only [uncurry_apply_pair] at h
  obtain ⟨b, hb_eq, h⟩ := bind_ok_inv h
  have hb_iff : b = true ↔ cleared.incarnation.probe_answered = .Yes := by
    cases hp : cleared.incarnation.probe_answered <;> rw [hp] at hb_eq <;>
      simp [← ok_inj hb_eq]
  have hzwp_iff :
      (((decide ¬(cleared.incarnation.send.una = cleared.incarnation.send.iss) && decide (cleared.incarnation.send.window = 0#u64)) && b) = true) ↔
      (cleared.incarnation.send.window = 0#u64 ∧ cleared.incarnation.probe_answered = .Yes ∧ decide (cleared.incarnation.send.una = cleared.incarnation.send.iss) = false) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, hb_iff]
    exact ⟨fun ⟨⟨hs, hw⟩, hp⟩ => ⟨hw, hp, hs⟩, fun ⟨hw, hp, hs⟩ => ⟨⟨hs, hw⟩, hp⟩⟩
  obtain ⟨dueCount, hcount, h⟩ := bind_ok_inv h
  have countOnExpiry (finite : since.val < seq.FAR.val)
      (unanswered : ¬ (cleared.incarnation.send.window = 0#u64 ∧ cleared.incarnation.probe_answered = .Yes ∧
        decide (cleared.incarnation.send.una = cleared.incarnation.send.iss) = false)) :
      dueCount = core.num.U8.saturating_add cleared.incarnation.retrans.retransmissions 1#u8 := by
    have finite' : since < seq.FAR := finite
    have eligible : ¬ (((decide ¬ (cleared.incarnation.send.una = cleared.incarnation.send.iss) &&
        decide (cleared.incarnation.send.window = 0#u64)) && b) = true) := fun answered =>
      unanswered (hzwp_iff.mp answered)
    have takeCount :
        (decide (since < seq.FAR) &&
          decide ¬ (((decide ¬ (cleared.incarnation.send.una = cleared.incarnation.send.iss) &&
            decide (cleared.incarnation.send.window = 0#u64)) && b) = true)) = true := by
      rw [decide_eq_true finite', decide_eq_true eligible]
      rfl
    rw [ite_eq_left takeCount] at hcount
    exact (ok_inj hcount).symm
  obtain ⟨⟨_, b1, b2, _, rep⟩, hr1_eq, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hr1_post :
      (since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤
        (core.num.U8.saturating_add cleared.incarnation.retrans.retransmissions 1#u8).val ∧
        ¬ (cleared.incarnation.send.window = 0#u64 ∧ cleared.incarnation.probe_answered = .Yes ∧ decide (cleared.incarnation.send.una = cleared.incarnation.send.iss) = false)) →
      b1 = true ∧ b2 = true ∧
      (cleared.incarnation.retrans.r1_advised = false → cleared.settings.reports = .On →
        rep.r1 = true ∧ rep.pending = true) := by
    rintro ⟨hsince_lt, hel_r1, hnot_zwp⟩
    have hlt_since : since < seq.FAR := hsince_lt
    have hge_r1 : dueCount ≥ conn.R1_RETRANSMISSIONS := by
      rw [countOnExpiry hsince_lt hnot_zwp]
      exact hel_r1
    split at hr1_eq
    · obtain ⟨⟨_, b3', _, r1'⟩, hinner, hr1_eq⟩ := bind_ok_inv hr1_eq
      have hpair := (Prod.mk.inj (ok_inj hr1_eq)).2
      have hb1 : b1 = b3' := (Prod.mk.inj hpair).1.symm
      have hb2 : b2 = true := (Prod.mk.inj (Prod.mk.inj hpair).2).1.symm
      have hrep_eq : rep = r1' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hpair).2).2).2.symm
      subst hb1; subst hb2; subst hrep_eq
      cases hadv : cleared.incarnation.retrans.r1_advised
      · simp only [hadv, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hinner
        cases henab : cleared.settings.reports
        · rw [henab] at hinner
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hinner
          have hp2 := (Prod.mk.inj (ok_inj hinner)).2
          exact ⟨(Prod.mk.inj hp2).1.symm, rfl, fun _ hOn => by cases hOn⟩
        · rw [henab] at hinner
          simp only [bind_ok, ↓reduceIte] at hinner
          have hp2 := (Prod.mk.inj (ok_inj hinner)).2
          exact ⟨(Prod.mk.inj hp2).1.symm, rfl, fun _ _ => by rw [← (Prod.mk.inj (Prod.mk.inj hp2).2).2]; exact ⟨rfl, rfl⟩⟩
      · simp only [hadv, ↓reduceIte] at hinner
        have hp2 := (Prod.mk.inj (ok_inj hinner)).2
        exact ⟨(Prod.mk.inj hp2).1.symm, rfl, fun hf => by cases hf⟩
    · rename_i hno_r1
      exfalso; apply hno_r1
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true hlt_since,
        decide_eq_true hge_r1, decide_eq_true_eq]
      exact ⟨⟨rfl, rfl⟩, fun hz => hnot_zwp (hzwp_iff.mp hz)⟩
  have hcond_iff :
      (((((decide (since < seq.FAR) && decide (dueCount > conn.R1_RETRANSMISSIONS)) &&
        decide (r2 < seq.FAR)) && decide (el ≥ r2)) &&
        decide ¬((decide ¬(cleared.incarnation.send.una = cleared.incarnation.send.iss) && decide (cleared.incarnation.send.window = 0#u64)) && b) = true) = true) ↔
      (since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val <
        (core.num.U8.saturating_add cleared.incarnation.retrans.retransmissions 1#u8).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
        ¬ (cleared.incarnation.send.window = 0#u64 ∧ cleared.incarnation.probe_answered = .Yes ∧
          decide (cleared.incarnation.send.una = cleared.incarnation.send.iss) = false)) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨finite, count⟩, r2Finite⟩, elapsed⟩, noAnswer⟩
      have unanswered := fun h => noAnswer (by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hzwp_iff.mpr h)
      have count' : conn.R1_RETRANSMISSIONS.val < dueCount.val := count
      rw [countOnExpiry finite unanswered] at count'
      have elapsed' : r2.val ≤ el.val := elapsed
      rw [hel_val] at elapsed'
      exact ⟨finite, count', r2Finite, elapsed', unanswered⟩
    · rintro ⟨finite, count, r2Finite, elapsed, unanswered⟩
      have count' : dueCount > conn.R1_RETRANSMISSIONS := by
        rw [countOnExpiry finite unanswered]
        exact count
      have elapsed' : el ≥ r2 := by
        change r2.val ≤ el.val
        rwa [hel_val]
      exact ⟨⟨⟨⟨finite, count'⟩, r2Finite⟩, elapsed'⟩,
        fun answered => unanswered (hzwp_iff.mp (by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using answered))⟩
  have hdef := retrans_limits_default_rfc
  split at h
  · rename_i hcond
    have hcond_p := hcond_iff.mp hcond
    obtain ⟨⟨s_st, b3⟩, hst_eq, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hs_eq : s_st = cleared.incarnation.state ∧ (b3 = true ↔ cleared.incarnation.state = .SynReceived) := by
      cases hcst : cleared.incarnation.state <;> rw [hcst] at hst_eq <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_eq) <;> simp
    obtain ⟨rfl, hb3_iff⟩ := hs_eq
    rw [reopen_has_saved_eq, bind_ok] at h
    split at h
    · rename_i hrtw
      have hrtw_p : cleared.incarnation.state = .SynReceived ∧ cleared.reopen.from_tw = true ∧ cleared.reopen.saved.isSome = true := by
        simp only [Bool.and_eq_true] at hrtw
        exact ⟨hb3_iff.mp hrtw.1.1, hrtw.1.2, hrtw.2⟩
      unfold arrive.Conn.restore_time_wait_at at h
      obtain ⟨self1, hrtw_eq, h⟩ := bind_ok_inv h
      obtain ⟨hs1_st, hs1_r1a, hs1_neg, hs1_r1, hs1_pend, _⟩ :=
        restore_time_wait_fields iR iM eR eM _ self1 hrtw_eq hrtw_p.2.2
      obtain ⟨b4, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨hc'_st, hc'_rxt, hc'_rep⟩ := close_row_fields iR iM eR eM _ c' h
        refine ⟨fun _ => ⟨fun _ => Or.inr ⟨hc'_st, by rw [hc'_rep], by rw [hc'_rep]⟩,
          fun h2 => absurd ⟨hrtw_p.2.1, hrtw_p.2.2⟩ h2.2.1,
          fun h3 => absurd ⟨hrtw_p.1, Or.inl ⟨hrtw_p.2.1, hrtw_p.2.2⟩⟩ h3⟩,
          fun hz => False.elim (hcond_p.2.2.2.2 hz),
          fun hr1 => by
            obtain ⟨hb1, hb2, hrep⟩ := hr1_post (by rw [hsince_def]; exact hr1)
            refine ⟨by rw [hc'_rxt, hs1_r1a]; exact hb1,
              by rw [hc'_rxt, hs1_neg]; exact hb2, fun h1 h2 =>
              ⟨by rw [hc'_rep]; dsimp only; rw [hs1_r1]; exact (hrep h1 h2).1,
               by rw [hc'_rep]⟩⟩,
          ⟨hdef.1, hdef.2.1, hdef.2.2.2⟩⟩
      · have hc' := ok_inj h
        rw [← hc']
        refine ⟨fun _ => ⟨fun _ => Or.inl hs1_st, fun h2 => absurd ⟨hrtw_p.2.1, hrtw_p.2.2⟩ h2.2.1,
          fun h3 => absurd ⟨hrtw_p.1, Or.inl ⟨hrtw_p.2.1, hrtw_p.2.2⟩⟩ h3⟩,
          fun hz => False.elim (hcond_p.2.2.2.2 hz),
          fun hr1 => by
            obtain ⟨hb1, hb2, hrep⟩ := hr1_post (by rw [hsince_def]; exact hr1)
            exact ⟨hs1_r1a.trans hb1, hs1_neg.trans hb2, fun h1 h2 =>
              ⟨hs1_r1.trans (hrep h1 h2).1, hs1_pend.trans (hrep h1 h2).2⟩⟩,
          ⟨hdef.1, hdef.2.1, hdef.2.2.2⟩⟩
    · rename_i hno_rtw
      have hno_rtw_p : ¬ (cleared.incarnation.state = .SynReceived ∧ cleared.reopen.from_tw = true ∧ cleared.reopen.saved.isSome = true) := by
        rintro ⟨h1, h2, h3⟩; apply hno_rtw
        simp [hb3_iff.mpr h1, h2, h3]
      obtain ⟨b4, hb4_eq, h⟩ := bind_ok_inv h
      have hb4_iff : b4 = true ↔ cleared.incarnation.state = .SynReceived := by
        cases hcst : cleared.incarnation.state <;> rw [hcst] at hb4_eq <;> simp [← ok_inj hb4_eq]
      obtain ⟨⟨o_op, b5⟩, hop_eq, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have ho_eq : o_op = cleared.incarnation.opened ∧ (b5 = true ↔ cleared.incarnation.opened = .Passive) := by
        cases hop : cleared.incarnation.opened <;> rw [hop] at hop_eq <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hop_eq) <;> simp
      obtain ⟨rfl, hb5_iff⟩ := ho_eq
      split at h
      · rename_i hlis
        have hlis_p : cleared.incarnation.state = .SynReceived ∧ cleared.incarnation.opened = .Passive := by
          simp only [Bool.and_eq_true] at hlis
          exact ⟨hb4_iff.mp hlis.1, hb5_iff.mp hlis.2⟩
        unfold arrive.Conn.listen_again at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        have hc' := ok_inj h
        rw [← hc']
        refine ⟨fun _ => ⟨fun h1 => absurd h1 hno_rtw_p, fun _ => rfl,
          fun h3 => absurd ⟨hlis_p.1, Or.inr hlis_p.2⟩ h3⟩,
          fun hz => False.elim (hcond_p.2.2.2.2 hz),
          fun hr1 => hr1_post (by rw [hsince_def]; exact hr1),
          ⟨hdef.1, hdef.2.1, hdef.2.2.2⟩⟩
      · rename_i hno_lis
        have hno_lis_p : ¬ (cleared.incarnation.state = .SynReceived ∧ cleared.incarnation.opened = .Passive) := by
          rintro ⟨h1, h2⟩; apply hno_lis; simp [hb4_iff.mpr h1, hb5_iff.mpr h2]
        obtain ⟨r1, hr1_c, h⟩ := bind_ok_inv h
        unfold ring.Ring.clear at hr1_c; have hr1' := ok_inj hr1_c
        obtain ⟨r3, hr3_c, h⟩ := bind_ok_inv h
        unfold ring.Ring.clear at hr3_c; have hr3' := ok_inj hr3_c
        obtain ⟨r4, hr4_c, h⟩ := bind_ok_inv h
        unfold assemble.Runs.clear at hr4_c; have hr4' := ok_inj hr4_c
        obtain ⟨r5, hr5_c, h⟩ := bind_ok_inv h
        unfold assemble.Runs.clear at hr5_c; have hr5' := ok_inj hr5_c
        unfold arrive.Conn.close_row at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
        have hc' := ok_inj h
        rw [← hc', ← hr1', ← hr3', ← hr4', ← hr5']
        refine ⟨fun _ => ⟨fun h1 => absurd h1 hno_rtw_p, fun h2 => absurd ⟨h2.1, h2.2.2⟩ hno_lis_p,
          fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
          fun hz => False.elim (hcond_p.2.2.2.2 hz),
          fun hr1 => by
            obtain ⟨hb1, hb2, hrep⟩ := hr1_post (by rw [hsince_def]; exact hr1)
            exact ⟨hb1, hb2, fun hf hon => ⟨(hrep hf hon).1, rfl⟩⟩,
          ⟨hdef.1, hdef.2.1, hdef.2.2.2⟩⟩
  · rename_i hcond
    have hnot_p : ¬ (since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val <
        (core.num.U8.saturating_add cleared.incarnation.retrans.retransmissions 1#u8).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
        ¬ (cleared.incarnation.send.window = 0#u64 ∧ cleared.incarnation.probe_answered = .Yes ∧ decide (cleared.incarnation.send.una = cleared.incarnation.send.iss) = false)) :=
      fun hp => hcond (hcond_iff.mpr hp)
    by_cases empty : cleared.incarnation.send.max = cleared.incarnation.send.una
    · rw [ite_eq_left empty, output.Conn.backoff_waiting_first] at h
      rw [waiting_first_ecn_read, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      have frame : c'.incarnation.state = cleared.incarnation.state ∧
          c'.incarnation.retrans.r1_advised = b1 ∧
          c'.incarnation.retrans.negative_advice_owed = b2 ∧ c'.reports = rep := by
        split at h
        · obtain ⟨_, h1, h⟩ := bind_ok_inv h
          obtain ⟨_, _, _, u1⟩ := arm_idle_update iR iM eR eM _ _ h1
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, h2, h⟩ := bind_ok_inv h
            obtain ⟨_, _, u2⟩ := keep_alive_due_update iR iM eR eM _ _ _ h2
            obtain ⟨_, _, _, u3⟩ := arm_idle_update iR iM eR eM _ _ h
            rw [u3, u2, u1]
            exact ⟨rfl, rfl, rfl, rfl⟩
          · rw [← ok_inj h, u1]
            exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [← ok_inj h]
          exact ⟨rfl, rfl, rfl, rfl⟩
      rw [frame.1, frame.2.1, frame.2.2.1, frame.2.2.2]
      exact ⟨fun hp => False.elim (hnot_p (by rw [hsince_def, hr2_def]; exact hp)),
        fun _ => rfl,
        fun hr1 => hr1_post (by rw [hsince_def]; exact hr1),
        ⟨hdef.1, hdef.2.1, hdef.2.2.2⟩⟩
    · rw [ite_eq_right empty] at h
      obtain ⟨r1, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _, _, _, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨self1, hself1_eq, h⟩ := bind_ok_inv h
      obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM _
      rw [hmask] at hself1_eq
      have hself1 := ok_inj hself1_eq
      rw [← hself1] at h
      obtain ⟨t, _, h⟩ := bind_ok_inv h
      obtain ⟨i1, _, h⟩ := bind_ok_inv h
      obtain ⟨i2, _, h⟩ := bind_ok_inv h
      obtain ⟨t1, _, h⟩ := bind_ok_inv h
      obtain ⟨i3, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      have hc' := ok_inj h
      rw [← hc']
      refine ⟨fun hp => False.elim (hnot_p (by rw [hsince_def, hr2_def]; exact hp)),
        fun _ => rfl,
        fun hr1 => hr1_post (by rw [hsince_def]; exact hr1),
        ⟨hdef.1, hdef.2.1, hdef.2.2.2⟩⟩

/-! ## Gap 2: Karn's algorithm for non-Timestamp RTT sampling -/

/-- RFC 6298 §3 and RFC 9293 §3.8.1 (MUST-18, `RttSamplesOk`):
- `sent_karn`: clears `karn.active` on any retransmission (`seq < prev_max`);
  arms `{ seq := end, sent_at := now, active := true }` on a fresh segment when
  no Karn measurement is active and Timestamps are `Off`.
- `sample_karn`: clears `karn.active`; when `now ≥ sent_at`, passes a
  non-retransmitted, non-timestamp-disambiguated `TcpSample` (with RTT
  `now - sent_at`, matching `TcpProtoSpec.Entry.rtt`) to `rtt.Tcp.observe`, and
  leaves `rtt` unchanged when `now < sent_at`.
- `sample_from_ack`: when `agreed.stamps = .Off` and `karn.active = true` and
  `ack ≥ karn.seq`, invokes `sample_karn` and clears `karn.active`; when
  `agreed.stamps = .Off` and `karn.active = false` (e.g. after a retransmission
  cleared it), leaves the connection untouched so retransmitted segments never
  produce RTT samples. -/
theorem karn_rtt_rfc {B E : Type} {Message : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_sent c_karn c_ack : conn.Conn B E)
    (s e prev_max now ack : U64) (stamps : Option (U32 × U32))
    (h_sent : output.Conn.sent_karn iR iM eR eM c s e prev_max now = ok c_sent)
    (h_karn : arrive.Conn.sample_karn iR iM eR eM c = ok c_karn)
    (h_ack : arrive.Conn.sample_from_ack iR iM eR eM c stamps ack = ok c_ack) :
    (s.val < prev_max.val → c_sent.incarnation.karn.active = false) ∧
    (prev_max.val ≤ s.val → c.incarnation.karn.active = false → c.incarnation.agreed.stamps = .Off →
      c_sent.incarnation.karn = { seq := e, sent_at := now, active := true }) ∧
    (c_karn.incarnation.karn.active = false ∧
      (c.now.val < c.incarnation.karn.sent_at.val → c_karn.incarnation.rtt = c.incarnation.rtt) ∧
      (c.incarnation.karn.sent_at.val ≤ c.now.val →
        fictionet_core.rtt.Tcp.observe c.incarnation.rtt_config c.incarnation.rtt
          { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
            retransmitted := false, timestamp_disambiguated := false } = ok c_karn.incarnation.rtt ∧
        (TcpProtoSpec.Entry.rtt (Message := Message) c.now.val
          (c.now.val - c.incarnation.karn.sent_at.val)).time = c.now.val)) ∧
    (c.incarnation.agreed.stamps = .Off → c.incarnation.karn.active = true → c.incarnation.karn.seq.val ≤ ack.val →
      c_ack = c_karn ∧ c_ack.incarnation.karn.active = false) ∧
    (c.incarnation.agreed.stamps = .Off → (c.incarnation.karn.active = false ∨ ack.val < c.incarnation.karn.seq.val) →
      c_ack = c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    unfold output.Conn.sent_karn at h_sent
    have hlt' : s < prev_max := hlt
    rw [ite_eq_left hlt'] at h_sent
    have hc := ok_inj h_sent
    subst hc; rfl
  · intro hge hinact hoff
    unfold output.Conn.sent_karn at h_sent
    have hnot : ¬ (s < prev_max) := by
      intro hlt; have : s.val < prev_max.val := hlt; omega
    rw [ite_eq_right hnot, hoff] at h_sent
    simp only [bind_ok, uncurry_apply_pair, hinact] at h_sent
    have hc := ok_inj h_sent
    subst hc; rfl
  · unfold arrive.Conn.sample_karn at h_karn
    by_cases hlt : c.now < c.incarnation.karn.sent_at
    · have hlt_v : c.now.val < c.incarnation.karn.sent_at.val := hlt
      rw [ite_eq_left hlt] at h_karn
      have hc := ok_inj h_karn
      subst hc
      exact ⟨rfl, fun _ => rfl, fun hge => by omega⟩
    · have hge_v : c.incarnation.karn.sent_at.val ≤ c.now.val := by
        have : ¬ (c.now.val < c.incarnation.karn.sent_at.val) := hlt; omega
      rw [ite_eq_right hlt] at h_karn
      unfold arrive.Conn.observe_rtt at h_karn
      obtain ⟨_, -, h_karn⟩ := bind_ok_inv h_karn
      obtain ⟨_, -, h_karn⟩ := bind_ok_inv h_karn
      obtain ⟨t, ht, h_karn⟩ := bind_ok_inv h_karn
      have hc := ok_inj h_karn
      subst hc
      exact ⟨rfl, fun hlt' => by omega, fun _ => ⟨ht, rfl⟩⟩
  · intro hoff hact hge
    unfold arrive.Conn.sample_from_ack at h_ack
    rw [hoff] at h_ack
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hact,
      Bool.true_and] at h_ack
    have hge' : ack ≥ c.incarnation.karn.seq := hge
    simp only [hge', decide_true, ↓reduceIte] at h_ack
    have hc_eq : { c with incarnation.agreed := { c.incarnation.agreed with stamps := conn.Stamps.Off } } = c := by
      rw [← hoff]
    rw [hc_eq, h_karn] at h_ack
    have heq := ok_inj h_ack
    subst heq
    unfold arrive.Conn.sample_karn at h_karn
    by_cases hlt : c.now < c.incarnation.karn.sent_at
    · rw [ite_eq_left hlt] at h_karn; have hc := ok_inj h_karn; subst hc; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hlt] at h_karn
      unfold arrive.Conn.observe_rtt at h_karn
      obtain ⟨_, -, h_karn⟩ := bind_ok_inv h_karn
      obtain ⟨_, -, h_karn⟩ := bind_ok_inv h_karn
      obtain ⟨t, _, h_karn⟩ := bind_ok_inv h_karn
      have hc := ok_inj h_karn; subst hc; exact ⟨rfl, rfl⟩
  · intro hoff hor
    unfold arrive.Conn.sample_from_ack at h_ack
    rw [hoff] at h_ack
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h_ack
    have hcond : ¬ ((c.incarnation.karn.active && decide (ack ≥ c.incarnation.karn.seq)) = true) := by
      rcases hor with hinact | hlt
      · simp [hinact]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro _ hge
        have : c.incarnation.karn.seq.val ≤ ack.val := hge
        omega
    rw [ite_eq_right hcond] at h_ack
    have hc_eq : { c with incarnation.agreed := { c.incarnation.agreed with stamps := conn.Stamps.Off } } = c := by
      rw [← hoff]
    rw [hc_eq] at h_ack
    exact (ok_inj h_ack).symm

/-! ## Gap 3: IP fields — Diffserv/TOS and TTL/Hop Limit -/

/-- RFC 9293 §3.9.1.9 (MUST-48), §3.9.2 (MUST-49, `IpFieldsOk`), and RFC 1122
§3.2.1.7:
- `set_hop_limit` rejects `some 0#u8` (returning `false` and leaving
  `hop_limit` unchanged) and accepts `none` or `some v` with `v ≠ 0#u8`
  (returning `true` and setting `c'.settings.hop_limit = hop_limit`).
- `set_tos` sets `c'.settings.tos = tos`.
- `send_of_with` populates `IpSend.tos = tos`, `IpSend.hop_limit = hop_limit`,
  `IpSend.protocol = 6#u8` (`TcpProtoSpec.protocolTcp`), and
  `dont_fragment = true` (RFC 7323 §5.7). -/
theorem ip_fields_rfc {B E : Type} {Message : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_hl c_tos : conn.Conn B E) (accepted : Bool)
    (hop_limit : Option U8) (tos : U8)
    (network : fictionet_proto_tcp.segment.Network) (len : Usize)
    (ip : fictionet_interface_datagrams.IpSend U32 Unit)
    (h_hl : conn.Conn.set_hop_limit iR iM eR eM c hop_limit = ok (accepted, c_hl))
    (h_tos : conn.Conn.set_tos iR iM eR eM c tos = ok c_tos)
    (h_send : send_of_with network len tos hop_limit = ok ip) :
    (hop_limit = some 0#u8 → accepted = false ∧ c_hl = c) ∧
    ((hop_limit = none ∨ ∃ v, hop_limit = some v ∧ v ≠ 0#u8) →
      accepted = true ∧ c_hl.settings.hop_limit = hop_limit) ∧
    (c_tos.settings.tos = (tos &&& 252#u8)) ∧
    (ip.tos = tos ∧ ip.hop_limit = hop_limit ∧
      ip.protocol = 6#u8 ∧ ip.protocol.val = TcpProtoSpec.protocolTcp.toNat ∧
      ip.dont_fragment = true) ∧
    (∀ (cfg : TcpProtoSpec.EndpointConfig) (t : Nat) (v : U8),
      hop_limit = some v → v ≠ 0#u8 →
      TcpProtoSpec.ttlNow (Message := Message) cfg [.user t (.setTtl v.val)] = v.val ∧
      TcpProtoSpec.diffservNow (Message := Message) cfg [.user t (.setDiffserv tos.val)] = tos.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    subst h0
    unfold conn.Conn.set_hop_limit at h_hl
    simp only [↓reduceIte] at h_hl
    have hp := Prod.mk.inj (ok_inj h_hl)
    exact ⟨hp.1.symm, hp.2.symm⟩
  · intro hok
    unfold conn.Conn.set_hop_limit at h_hl
    rcases hok with rfl | ⟨v, rfl, hne⟩
    · dsimp only at h_hl
      obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM { c with settings.hop_limit := none }
      rw [hmask, bind_ok] at h_hl
      have hp := Prod.mk.inj (ok_inj h_hl)
      exact ⟨hp.1.symm, by rw [← hp.2]⟩
    · dsimp only at h_hl
      rw [ite_eq_right hne] at h_hl
      obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM { c with settings.hop_limit := some v }
      rw [hmask, bind_ok] at h_hl
      have hp := Prod.mk.inj (ok_inj h_hl)
      exact ⟨hp.1.symm, by rw [← hp.2]⟩
  · unfold conn.Conn.set_tos at h_tos
    simp only [lift, bind_ok] at h_tos
    obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM { c with settings.tos := tos &&& 252#u8 }
    rw [hmask] at h_tos
    rw [← ok_inj h_tos]
  · unfold send_of_with at h_send
    obtain ⟨⟨src, dst⟩, _, h_send⟩ := bind_ok_inv h_send
    obtain ⟨plen, _, h_send⟩ := bind_ok_inv h_send
    have hip := ok_inj h_send
    subst hip
    exact ⟨rfl, rfl, by simp [PROTOCOL], by simp [PROTOCOL, TcpProtoSpec.protocolTcp], rfl⟩
  · intro cfg t v _ _
    simp [TcpProtoSpec.ttlNow, TcpProtoSpec.diffservNow, TcpProtoSpec.lastCall]

/-! ## Gap 4: Upward asynchronous reports & urgent data -/

/-- Zero-cost steady-state `Takes::pull` fast path: when `reports_owed = false`,
`Takes::pull` returns `Pulled.Nothing` without scanning any rows. -/
theorem takes_pull_fast_path_rfc {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (h : s.reports_owed = false) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) := by
  unfold
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  simp [h]

/-- RFC 9293 §§3.6, 3.8.3, 3.8.5, 3.9.1.8, 3.10.4 (MUST-12/32/33/47):
`conn.Conn.take_report` maps each pending report flag to its corresponding
`conn.Report` (matching `TcpProtoSpec.Report`) and clears the delivered flag. -/
theorem take_report_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (rep : Option conn.Report)
    (h : conn.Conn.take_report iR iM eR eM c = ok (rep, c')) :
    (c.reports.pending = false → rep = none ∧ c' = c) ∧
    (c.reports.pending = true → c.reports.close = .Normal →
      rep = some .ClosedNormally ∧ c'.reports.close = .None) ∧
    (c.reports.pending = true → c.reports.close = .Aborted →
      if c.reports.r1 then
        rep = some .ExcessiveRetransmission ∧ c'.reports.close = .Aborted ∧
          c'.reports.r1 = false ∧ c'.reports.pending = true
      else rep = some .Aborted ∧ c'.reports.close = .None) ∧
    (c.reports.pending = true → c.reports.close = .Closing →
      rep = some .Closing ∧ c'.reports.close = .None) ∧
    (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = true →
      rep = some (.Urgent c.reports.urgent_remaining) ∧ c'.reports.urgent = false) ∧
    (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
      c.reports.icmp.active = true →
      rep = some (.Icmp c.reports.icmp.ipv6 c.reports.icmp.kind c.reports.icmp.code) ∧
      c'.reports.icmp = conn.IcmpReport.NONE) ∧
    (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
      c.reports.icmp.active = false → c.reports.r1 = true →
      rep = some .ExcessiveRetransmission ∧ c'.reports.r1 = false) := by
  unfold conn.Conn.take_report at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    rw [hp] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := Prod.mk.inj (ok_inj h)
    exact ⟨e.1.symm, e.2.symm⟩
  · intro hp hcl
    cases hr : c.reports.r1 <;>
      simp_all only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        refresh_has_report_eq] <;>
      have e := Prod.mk.inj (ok_inj h) <;>
      exact ⟨e.1.symm, by rw [← e.2]⟩
  · intro hp hcl
    cases hr : c.reports.r1
    · simp_all only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        refresh_has_report_eq]
      have e := Prod.mk.inj (ok_inj h)
      exact ⟨e.1.symm, by rw [← e.2]⟩
    · simp_all only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      have e := Prod.mk.inj (ok_inj h)
      exact ⟨e.1.symm, by rw [← e.2], by rw [← e.2], by rw [← e.2]⟩
  · intro hp hcl
    cases hr : c.reports.r1 <;>
      simp_all only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        refresh_has_report_eq] <;>
      have e := Prod.mk.inj (ok_inj h) <;>
      exact ⟨e.1.symm, by rw [← e.2]⟩
  · intro hp hcl hurg
    cases hr : c.reports.r1 <;>
      simp_all only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        refresh_has_report_eq] <;>
      have e := Prod.mk.inj (ok_inj h) <;>
      exact ⟨e.1.symm, by rw [← e.2]⟩
  · intro hp hcl hurg hicmp
    cases hr : c.reports.r1 <;>
      simp_all only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        refresh_has_report_eq] <;>
      have e := Prod.mk.inj (ok_inj h) <;>
      exact ⟨e.1.symm, by rw [← e.2]⟩
  · intro hp hcl hurg hicmp hr1
    rw [hp, hcl, hurg, hicmp, hr1] at h
    simp only [↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      refresh_has_report_eq] at h
    have e := Prod.mk.inj (ok_inj h)
    exact ⟨e.1.symm, by rw [← e.2]⟩

/-- RFC 9293 §3.6 (MUST-12, `CloseReportOk`) and §3.10.4 (`CloseCallOk`):
- `arrive.Conn.after_ack` in `LastAck` with FIN acknowledged closes the row and
  queues `CloseReport.Normal` (`TcpProtoSpec.Report.closedNormally`).
- `user.Conn.close` in `SynSent` with queued send data closes the row and
  queues `CloseReport.Closing` (`TcpProtoSpec.Report.closing`). -/
theorem close_report_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_ack c_close : conn.Conn B E) (step : arrive.Step)
    (cres : core.result.Result Unit user.CallError)
    (h_ack : arrive.Conn.after_ack iR iM eR eM c = ok (step, c_ack))
    (h_close : user.Conn.close iR iM eR eM c = ok (cres, c_close)) :
    (∀ finAt : U64, c.incarnation.state = .LastAck → c.incarnation.send.fin = .Sent finAt → finAt.val < c.incarnation.send.una.val →
      step = .Drop ∧ c_ack.state = .Closed ∧
      c_ack.reports.close = .Normal ∧ c_ack.reports.pending = true) ∧
    (c.incarnation.state = .SynSent → c.incarnation.send.fin = .None → 0 < c.send_buffer.len.val →
      cres = .Ok () ∧ c_close.state = .Closed ∧
      c_close.reports.close = .Closing ∧ c_close.reports.pending = true) := by
  refine ⟨?_, ?_⟩
  · intro finAt hst hfin hlt
    unfold arrive.Conn.after_ack at h_ack
    rw [hfin] at h_ack
    have hgt : c.incarnation.send.una > finAt := hlt
    simp only [bind_ok, uncurry_apply_pair, hgt, decide_true, ↓reduceIte, hst] at h_ack
    obtain ⟨self1, hcr, h_ack⟩ := bind_ok_inv h_ack
    unfold arrive.Conn.close_row at hcr
    simp only [lift, bind_ok] at hcr
    obtain ⟨⟨_, _⟩, -, hcr⟩ := bind_ok_inv hcr
    have hc1 := ok_inj hcr
    have e := Prod.mk.inj (ok_inj h_ack)
    rw [← e.2, ← hc1]
    exact ⟨e.1.symm, rfl, rfl, rfl⟩
  · intro hst hfin hpos
    unfold user.Conn.close user.Conn.close_refusal at h_close
    rw [hfin, hst] at h_close
    have hgt : c.send_buffer.len > 0#usize := hpos
    simp only [bind_ok, hgt, ↓reduceIte, ring.Ring.clear] at h_close
    obtain ⟨self1, hcr, h_close⟩ := bind_ok_inv h_close
    obtain ⟨_, -, h_close⟩ := bind_ok_inv h_close
    unfold arrive.Conn.close_row at hcr
    simp only [lift, bind_ok] at hcr
    obtain ⟨⟨_, _⟩, -, hcr⟩ := bind_ok_inv hcr
    have hc1 := ok_inj hcr
    split at h_close
    all_goals
      try simp only [lift, bind_ok] at h_close
      have e := Prod.mk.inj (ok_inj h_close)
      rw [← e.2, ← hc1]
      exact ⟨e.1.symm, rfl, rfl, rfl⟩

/-- RFC 9293 §3.8.5 (MUST-32, MUST-33, `UrgentReportOk`) and §3.10.7.4 Sixth
Check: `arrive.Conn.note_urgent` advances `recv.urgent = max recv.urgent up`,
updates `recv_cold.consumed`, and whenever `up > consumed` and either
`¬urgent_signaled` or `up > prev`, sets `urgent_signaled = true`,
`reports.urgent = true`, `reports.pending = true`, and
`reports.urgent_remaining = recv.urgent - consumed` (matching
`conn.Conn.urgent_remaining`). -/
theorem note_urgent_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (seg : arrive.Seg) (base up rem : U64)
    (h_up : seq.lift_seq base
      (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) = ok up)
    (h_note : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c')
    (h_rem : conn.Conn.urgent_remaining iR iM eR eM c' = ok rem) :
    c'.incarnation.recv.urgent.val = max c.incarnation.recv.urgent.val up.val ∧
    rem.val = c'.incarnation.recv.urgent.val - c'.incarnation.recv_cold.consumed.val ∧
    (c'.incarnation.recv_cold.consumed.val < up.val →
      (c.incarnation.recv_cold.urgent_signaled = false ∨ c.incarnation.recv.urgent.val < up.val) →
      c'.incarnation.recv_cold.urgent_signaled = true ∧
      c'.reports.urgent = true ∧
      c'.reports.pending = true ∧
      c'.reports.urgent_remaining.val = c'.incarnation.recv.urgent.val - c'.incarnation.recv_cold.consumed.val ∧
      c'.reports.urgent_remaining = rem) := by
  unfold arrive.Conn.note_urgent at h_note
  simp only [lift, bind_ok] at h_note
  obtain ⟨held, _, h_note⟩ := bind_ok_inv h_note
  obtain ⟨cons, _, h_note⟩ := bind_ok_inv h_note
  rw [h_up, bind_ok] at h_note
  obtain ⟨newUrg, hnewUrg, h_note⟩ := bind_ok_inv h_note
  have hnewUrg_val : newUrg.val = max c.incarnation.recv.urgent.val up.val := by
    by_cases hgt : up > c.incarnation.recv.urgent
    · rw [ite_eq_left hgt] at hnewUrg
      rw [← ok_inj hnewUrg]
      have : c.incarnation.recv.urgent.val < up.val := hgt
      omega
    · rw [ite_eq_right hgt] at hnewUrg
      rw [← ok_inj hnewUrg]
      have : ¬ (c.incarnation.recv.urgent.val < up.val) := hgt
      omega
  have hrem_val : rem.val = c'.incarnation.recv.urgent.val - c'.incarnation.recv_cold.consumed.val := by
    unfold conn.Conn.urgent_remaining at h_rem
    obtain ⟨r, hr, hrv⟩ := sub0_eq c'.incarnation.recv.urgent c'.incarnation.recv_cold.consumed
    rw [hr] at h_rem
    rw [← ok_inj h_rem, hrv]
  by_cases hgt_cons : up > cons
  · rw [ite_eq_left hgt_cons] at h_note
    split at h_note
    · obtain ⟨i6, hi6, h_note⟩ := bind_ok_inv h_note
      obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM _
      rw [hmask] at h_note
      have hc' := ok_inj h_note
      subst hc'
      have hi6_val := (sub_ok_val hi6).2
      refine ⟨hnewUrg_val, hrem_val, fun _ _ => ⟨rfl, rfl, rfl, hi6_val, ?_⟩⟩
      exact UScalar.eq_of_val_eq (by rw [hi6_val, hrem_val])
    · rename_i hnotif
      have hc' := ok_inj h_note
      subst hc'
      refine ⟨hnewUrg_val, hrem_val, fun _ hor => False.elim (hnotif ?_)⟩
      rcases hor with hs | hu
      · simp [hs]
      · have : up > c.incarnation.recv.urgent := hu
        simp [this]
  · rw [ite_eq_right hgt_cons] at h_note
    have hc' := ok_inj h_note
    subst hc'
    have hle : ¬ (cons.val < up.val) := hgt_cons
    exact ⟨hnewUrg_val, hrem_val, fun hlt _ => False.elim (hle hlt)⟩

/-- RFC 9293 §3.8.5 (MUST-30, MUST-31), §3.10.2 (`SendUrgentOk`):
- `user.Conn.send_written_urgent` with `urgent = true` sets
  `send_cold.urgent_active = true` and `send_cold.urgent = saturating_add una
  buffer.len`.
- `output.Conn.outgoing` sets the `URG` control bit (`Flags.ofNat.urg = true`)
  and `urgent = min (snd_up - seq) 65535` whenever `urgent_active ∧ ¬syn ∧
  una ≤ seq < snd_up`, and clears `URG` (with `urgent = 0`) otherwise (for
  plans without `URG` pre-set). -/
theorem send_urgent_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_wr : conn.Conn B E) (count : Usize)
    (plan : output.Plan) (window : U16) (out : fictionet_proto_tcp.segment.Outgoing)
    (h_wr : user.Conn.send_written_urgent iR iM eR eM c count true = ok (.Ok (), c_wr))
    (h_out : output.Conn.outgoing iR iM eR eM c plan window = ok out) :
    (c_wr.incarnation.send_cold.urgent_active = decide (0 < c_wr.send_buffer.len.val) ∧
      c_wr.incarnation.send_cold.urgent.val =
        min (UScalar.max .U64)
          (max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) +
            c_wr.send_buffer.len.val)) ∧
    ((c.incarnation.send_cold.urgent_active = true ∧
      (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
      c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val) →
      (TcpProtoSpec.Flags.ofNat out.flags.val).urg = true ∧
      out.urgent.val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535) ∧
    ((¬ (c.incarnation.send_cold.urgent_active = true ∧
      (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
      c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val)) →
      (TcpProtoSpec.Flags.ofNat plan.flags.val).urg = false →
      (TcpProtoSpec.Flags.ofNat out.flags.val).urg = false ∧ out.urgent = 0#u16) := by
  have hwr_post : c_wr.incarnation.send_cold.urgent_active = decide (0 < c_wr.send_buffer.len.val) ∧
      c_wr.incarnation.send_cold.urgent.val =
        min (UScalar.max .U64)
          (max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) +
            c_wr.send_buffer.len.val) := by
    unfold user.Conn.send_written_urgent at h_wr
    obtain ⟨o, _, h_wr⟩ := bind_ok_inv h_wr
    cases o with
    | some e =>
      have ep := (Prod.mk.inj (ok_inj h_wr)).1
      cases ep
    | none =>
      obtain ⟨pl, _, h_wr⟩ := bind_ok_inv h_wr
      rcases Bool.eq_false_or_eq_true pl with rfl | rfl
      · simp only [↓reduceIte] at h_wr
        have ep := (Prod.mk.inj (ok_inj h_wr)).1
        cases ep
      simp only [Bool.false_eq_true, ↓reduceIte] at h_wr
      obtain ⟨rm, _, h_wr⟩ := bind_ok_inv h_wr
      by_cases hgt : count > rm
      · rw [ite_eq_left hgt] at h_wr
        have ep := (Prod.mk.inj (ok_inj h_wr)).1
        cases ep
      · rw [ite_eq_right hgt] at h_wr
        obtain ⟨r, _, h_wr⟩ := bind_ok_inv h_wr
        simp only [lift, bind_ok] at h_wr
        obtain ⟨ts, hts, h_wr⟩ := bind_ok_inv h_wr
        have hts_val : ts.val = max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) := by
          have h1 : (1#u64 : U64).val = 1 := rfl
          unfold seq.max64 at hts
          split at hts <;> rename_i hcmp
          · rw [← ok_inj hts, core.num.U64.saturating_add_val_eq]
            have : c.incarnation.send.una.val < (core.num.U64.saturating_add c.incarnation.send.iss 1#u64).val := hcmp
            rw [core.num.U64.saturating_add_val_eq, h1] at this
            rw [h1]
            omega
          · rw [← ok_inj hts]
            have : ¬ (c.incarnation.send.una.val < (core.num.U64.saturating_add c.incarnation.send.iss 1#u64).val) := hcmp
            rw [core.num.U64.saturating_add_val_eq, h1] at this
            omega
        obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM _
        rw [hmask, bind_ok] at h_wr
        have hc := (Prod.mk.inj (ok_inj h_wr)).2
        subst hc
        refine ⟨?_, ?_⟩
        · show decide (r.len > 0#usize) = decide (0 < r.len.val)
          simp only [GT.gt, LT.lt]
          rfl
        · rw [core.num.U64.saturating_add_val_eq, hts_val]
          have hcast : (UScalar.cast UScalarTy.U64 r.len).val = r.len.val := by
            rw [UScalar.cast_val_eq]
            simp only [UScalarTy.numBits]
            have hlt : r.len.val < 2 ^ System.Platform.numBits := r.len.hBounds
            have hle : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
              rcases System.Platform.numBits_eq with e | e <;> simp [e]
            exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle)
          rw [hcast]
  unfold output.Conn.outgoing at h_out
  simp only [lift, bind_ok] at h_out
  obtain ⟨⟨self1, ack⟩, hself1_eq, h_out⟩ := bind_ok_inv h_out
  have hself1 : self1 = c := by
    split at hself1_eq
    · obtain ⟨_, _, hself1_eq⟩ := bind_ok_inv hself1_eq
      exact (Prod.mk.inj (ok_inj hself1_eq)).1.symm
    · exact (Prod.mk.inj (ok_inj hself1_eq)).1.symm
  subst self1
  obtain ⟨⟨e, ecn_on⟩, _, h_out⟩ := bind_ok_inv h_out
  obtain ⟨⟨e1, ecn_enabled⟩, _, h_out⟩ := bind_ok_inv h_out
  obtain ⟨⟨s, flags⟩, hfl_eq, h_out⟩ := bind_ok_inv h_out
  have hs_eq : s = c.incarnation.send ∧ flags.val.testBit 5 = plan.flags.val.testBit 5 := by
    have hbit5_or : ∀ (a b : U8), b.val.testBit 5 = false →
        (a ||| b).val.testBit 5 = a.val.testBit 5 := by
      intro a b hb
      rw [UScalar.val_or, Nat.testBit_or, hb, Bool.or_false]
    have hece5 : arrive.ECE.val.testBit 5 = false := by simp [arrive.ECE]; decide
    have hcwr5 : arrive.CWR.val.testBit 5 = false := by simp [arrive.CWR]; decide
    have hececwr5 : (arrive.ECE ||| arrive.CWR).val.testBit 5 = false := by
      rw [UScalar.val_or, Nat.testBit_or, hece5, hcwr5]; rfl
    split at hfl_eq
    · obtain ⟨i3, hi3, hfl_eq⟩ := bind_ok_inv hfl_eq
      have hpair := Prod.mk.inj (ok_inj hfl_eq)
      refine ⟨hpair.1.symm, ?_⟩
      rw [← hpair.2]
      split at hi3
      · rw [← ok_inj hi3]
        exact hbit5_or _ _ hececwr5
      · split at hi3
        · rw [← ok_inj hi3]; exact hbit5_or _ _ hece5
        · rw [← ok_inj hi3]
    · split at hfl_eq
      · obtain ⟨fl1, hfl1, hfl_eq⟩ := bind_ok_inv hfl_eq
        obtain ⟨i3, hi3, hfl_eq⟩ := bind_ok_inv hfl_eq
        have hpair := Prod.mk.inj (ok_inj hfl_eq)
        have hfl1_b5 : fl1.val.testBit 5 = plan.flags.val.testBit 5 := by
          split at hfl1
          · rw [← ok_inj hfl1]; exact hbit5_or _ _ hece5
          · rw [← ok_inj hfl1]
        refine ⟨hpair.1.symm, ?_⟩
        rw [← hpair.2]
        split at hi3
        · rw [← ok_inj hi3, hbit5_or _ _ hcwr5, hfl1_b5]
        · rw [← ok_inj hi3, hfl1_b5]
      · have hpair := Prod.mk.inj (ok_inj hfl_eq)
        exact ⟨hpair.1.symm, by rw [← hpair.2]⟩
  obtain ⟨hs_rfl, hfl_b5⟩ := hs_eq
  subst s
  obtain ⟨⟨flags1, urg⟩, hurg_eq, h_out⟩ := bind_ok_inv h_out
  obtain ⟨_, _, h_out⟩ := bind_ok_inv h_out
  obtain ⟨_, _, h_out⟩ := bind_ok_inv h_out
  have hout := ok_inj h_out
  subst hout
  have hsyn_bit : ((plan.flags &&& arrive.SYN) != 0#u8) =
      (TcpProtoSpec.Flags.ofNat plan.flags.val).syn := by
    have hh := has_syn plan.flags
    unfold arrive.has at hh
    simp only [lift, bind_ok] at hh
    exact ok_inj hh
  rw [hsyn_bit] at hurg_eq
  have hucond_iff :
      ((((c.incarnation.send_cold.urgent_active &&
          decide ¬(TcpProtoSpec.Flags.ofNat plan.flags.val).syn = true) &&
        decide (plan.seq ≥ c.incarnation.send.una)) &&
        decide (c.incarnation.send_cold.urgent > plan.seq)) = true) ↔
      (c.incarnation.send_cold.urgent_active = true ∧
        (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
        c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hge : (plan.seq ≥ c.incarnation.send.una) ↔ c.incarnation.send.una.val ≤ plan.seq.val := Iff.rfl
    have hgt : (c.incarnation.send_cold.urgent > plan.seq) ↔ plan.seq.val < c.incarnation.send_cold.urgent.val := Iff.rfl
    rw [hge, hgt]
    cases (TcpProtoSpec.Flags.ofNat plan.flags.val).syn <;> simp [and_assoc]
  refine ⟨hwr_post, ?_, ?_⟩
  · intro hp
    have hu := hucond_iff.mpr hp
    rw [ite_eq_left hu] at hurg_eq
    obtain ⟨d, hd, hurg_eq⟩ := bind_ok_inv hurg_eq
    obtain ⟨m, hm, hurg_eq⟩ := bind_ok_inv hurg_eq
    have hp2 := Prod.mk.inj (ok_inj hurg_eq)
    have hurg_bit : (TcpProtoSpec.Flags.ofNat flags1.val).urg = true := by
      rw [← hp2.1]
      simp only [TcpProtoSpec.Flags.ofNat, UScalar.val_or, Nat.testBit_or]
      have : arrive.URG.val.testBit 5 = true := by simp [arrive.URG]; decide
      rw [this, Bool.or_true]
    have hd_val := (sub_ok_val hd).2
    obtain ⟨m', hm', hm'_val⟩ := min64_eq d 65535#u64
    rw [hm'] at hm
    have hmeq := ok_inj hm
    subst hmeq
    have hm_val : m'.val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535 := by
      rw [hm'_val, hd_val]; rfl
    have hurg_val : urg.val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535 := by
      rw [← hp2.2, UScalar.cast_val_eq]
      simp only [UScalarTy.numBits]
      rw [hm_val]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hurg_bit, hurg_val⟩
  · intro hnp hno_urg
    have hu : ¬ ((((c.incarnation.send_cold.urgent_active &&
          decide ¬(TcpProtoSpec.Flags.ofNat plan.flags.val).syn = true) &&
        decide (plan.seq ≥ c.incarnation.send.una)) &&
        decide (c.incarnation.send_cold.urgent > plan.seq)) = true) :=
      fun ht => hnp (hucond_iff.mp ht)
    rw [ite_eq_right hu] at hurg_eq
    have hp2 := Prod.mk.inj (ok_inj hurg_eq)
    refine ⟨?_, hp2.2.symm⟩
    rw [← hp2.1]
    simp only [TcpProtoSpec.Flags.ofNat] at hno_urg ⊢
    rw [hfl_b5, hno_urg]

/-- RFC 9293 §3.9.1.8 (MUST-47, `IcmpOk`) and §3.9.2.2 (MUST-56): a soft ICMP
error whose lifted quoted sequence lies in `[SND.UNA, SND.MAX)` returns
`Effect.Kept` (never aborts), and when `reports.enabled = .On`, populates
`reports.icmp` and sets `reports.pending = true`. -/
theorem icmp_soft_report_rfc {B E : Type} {Message : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (m : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (q : U32) (pos : U64) (eff : icmp.Effect)
    (e : TcpProtoSpec.IcmpError Message)
    (hv : e.ipv6 = v6) (ht : e.type = m.kind.val) (hc : e.code = m.code.val)
    (hsoft : e.soft = true)
    (hpos : seq.lift_seq c.incarnation.send.una q = ok pos)
    (hin : c.incarnation.send.una.val ≤ pos.val ∧ pos.val < c.incarnation.send.max.val)
    (h : icmp.Conn.icmp_error iR iM eR eM c m v6 q = ok (eff, c')) :
    eff = .Kept ∧
    (c.settings.reports = .On →
      c'.reports.icmp = { active := true, ipv6 := v6, kind := m.kind, code := m.code } ∧
      c'.reports.pending = true) := by
  have hread : icmp.reading m v6 = ok .Soft := by
    unfold TcpProtoSpec.IcmpError.soft at hsoft
    rw [hv, ht, hc] at hsoft
    unfold icmp.reading
    cases v6
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsoft ⊢
      have hne4 : ¬ (m.kind = 4#u8) := by
        intro hk
        have hkv : m.kind.val = 4 := by rw [hk]; rfl
        rw [hkv] at hsoft; simp at hsoft
      rw [ite_eq_right hne4]
      by_cases h3 : m.kind = 3#u8
      · rw [ite_eq_left h3]
        have h3v : m.kind.val = 3 := by rw [h3]; rfl
        rw [h3v] at hsoft
        have hne4c : ¬ (m.code = 4#u8) := by
          intro hcd
          have hcv : m.code.val = 4 := by rw [hcd]; rfl
          rw [hcv] at hsoft; simp at hsoft
        have hne23 : ¬ ((decide (m.code = 2#u8) || decide (m.code = 3#u8)) = true) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rintro (hcd | hcd)
          · have hcv : m.code.val = 2 := by rw [hcd]; rfl
            rw [hcv] at hsoft; simp at hsoft
          · have hcv : m.code.val = 3 := by rw [hcd]; rfl
            rw [hcv] at hsoft; simp at hsoft
        rw [ite_eq_right hne4c, ite_eq_right hne23]
      · rw [ite_eq_right h3]
    · simp only [↓reduceIte] at hsoft ⊢
      have hne2 : ¬ (m.kind = 2#u8) := by
        intro hk
        have hkv : m.kind.val = 2 := by rw [hk]; rfl
        rw [hkv] at hsoft; simp at hsoft
      rw [ite_eq_right hne2]
      by_cases h1 : m.kind = 1#u8
      · rw [ite_eq_left h1]
        have h1v : m.kind.val = 1 := by rw [h1]; rfl
        rw [h1v] at hsoft
        have hne14 : ¬ ((decide (m.code = 1#u8) || decide (m.code = 4#u8)) = true) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rintro (hcd | hcd)
          · have hcv : m.code.val = 1 := by rw [hcd]; rfl
            rw [hcv] at hsoft; simp at hsoft
          · have hcv : m.code.val = 4 := by rw [hcd]; rfl
            rw [hcv] at hsoft; simp at hsoft
        rw [ite_eq_right hne14]
      · rw [ite_eq_right h1]
  unfold icmp.Conn.icmp_error icmp.Conn.icmp_error_with_quote at h
  rw [hread, bind_ok] at h
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  rw [hpos, bind_ok] at h
  have hnotlt : ¬ (pos < c.incarnation.send.una) := by
    intro hlt; have : pos.val < c.incarnation.send.una.val := hlt; omega
  have hnotge : ¬ (pos ≥ c.incarnation.send.max) := by
    intro hge; have : c.incarnation.send.max.val ≤ pos.val := hge; omega
  rw [ite_eq_right hnotlt, ite_eq_right hnotge] at h
  cases henab : c.settings.reports
  · rw [henab, bind_ok] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    change ok (icmp.Effect.Kept, _) = ok (eff, c') at h
    have reply := Prod.mk.inj (ok_inj h)
    exact ⟨reply.1.symm, fun enabled => by cases enabled⟩
  · rw [henab, bind_ok] at h
    simp only [↓reduceIte, bind_ok] at h
    let reported : conn.Conn B E :=
      { c with
        changed := true
        incarnation.soft_error := some m
        reports := { c.reports with
          icmp := { active := true, ipv6 := v6, kind := m.kind, code := m.code }
          pending := true } }
    change ok (icmp.Effect.Kept, reported) = ok (eff, c') at h
    have reply := Prod.mk.inj (ok_inj h)
    exact ⟨reply.1.symm, fun _ => ⟨by rw [← reply.2], by rw [← reply.2]⟩⟩

/-- Combined Tier-1 Gap 4 theorem (`upward_reports_and_urgent_rfc`):
summarizes the zero-cost `Takes::pull` fast path, `take_report` upward delivery
and clearing, `note_urgent`, `send_written_urgent` + `outgoing` URG framing,
and `icmp_error` soft-error upward reporting against `TcpProtoSpec`. -/
theorem upward_reports_and_urgent_rfc {M Bf Rn Rw Ow Message : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (c c_rep c_urg c_wr c_icmp : conn.Conn Bf Rn)
    (rep : Option conn.Report) (seg : arrive.Seg) (base up rem : U64)
    (count : Usize) (plan : output.Plan) (window : U16)
    (out : fictionet_proto_tcp.segment.Outgoing)
    (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (q : U32) (pos : U64)
    (eff : icmp.Effect) (e : TcpProtoSpec.IcmpError Message)
    (h_rep : conn.Conn.take_report
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok (rep, c_rep))
    (h_up : seq.lift_seq base
      (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) = ok up)
    (h_note : arrive.Conn.note_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c seg base = ok c_urg)
    (h_rem : conn.Conn.urgent_remaining
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c_urg = ok rem)
    (h_wr : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c count true = ok (.Ok (), c_wr))
    (h_out : output.Conn.outgoing
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c plan window = ok out)
    (hv : e.ipv6 = v6) (ht : e.type = m.kind.val) (hc : e.code = m.code.val)
    (hpos : seq.lift_seq c.incarnation.send.una q = ok pos)
    (h_icmp : icmp.Conn.icmp_error
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c m v6 q = ok (eff, c_icmp)) :
    (s.reports_owed = false →
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        mem s now = ok (.Nothing, s)) ∧
    ((c.reports.pending = true → c.reports.close = .Normal →
        rep = some .ClosedNormally ∧ c_rep.reports.close = .None) ∧
      (c.reports.pending = true → c.reports.close = .Aborted →
        if c.reports.r1 then
          rep = some .ExcessiveRetransmission ∧ c_rep.reports.close = .Aborted ∧
            c_rep.reports.r1 = false ∧ c_rep.reports.pending = true
        else rep = some .Aborted ∧ c_rep.reports.close = .None) ∧
      (c.reports.pending = true → c.reports.close = .Closing →
        rep = some .Closing ∧ c_rep.reports.close = .None) ∧
      (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = true →
        rep = some (.Urgent c.reports.urgent_remaining) ∧ c_rep.reports.urgent = false) ∧
      (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
        c.reports.icmp.active = true →
        rep = some (.Icmp c.reports.icmp.ipv6 c.reports.icmp.kind c.reports.icmp.code) ∧
        c_rep.reports.icmp = conn.IcmpReport.NONE) ∧
      (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
        c.reports.icmp.active = false → c.reports.r1 = true →
        rep = some .ExcessiveRetransmission ∧ c_rep.reports.r1 = false)) ∧
    (c_urg.incarnation.recv.urgent.val = max c.incarnation.recv.urgent.val up.val ∧
      (c_urg.incarnation.recv_cold.consumed.val < up.val →
        (c.incarnation.recv_cold.urgent_signaled = false ∨ c.incarnation.recv.urgent.val < up.val) →
        c_urg.reports.urgent = true ∧ c_urg.reports.pending = true ∧
        c_urg.reports.urgent_remaining.val = c_urg.incarnation.recv.urgent.val - c_urg.incarnation.recv_cold.consumed.val ∧
        c_urg.reports.urgent_remaining = rem)) ∧
    (c_wr.incarnation.send_cold.urgent_active = decide (0 < c_wr.send_buffer.len.val) ∧
      c_wr.incarnation.send_cold.urgent.val =
        min (UScalar.max .U64)
          (max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) +
            c_wr.send_buffer.len.val) ∧
      ((c.incarnation.send_cold.urgent_active = true ∧
        (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
        c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val) →
        (TcpProtoSpec.Flags.ofNat out.flags.val).urg = true ∧
        out.urgent.val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535) ∧
      ((¬ (c.incarnation.send_cold.urgent_active = true ∧
        (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
        c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val)) →
        (TcpProtoSpec.Flags.ofNat plan.flags.val).urg = false →
        (TcpProtoSpec.Flags.ofNat out.flags.val).urg = false ∧ out.urgent = 0#u16)) ∧
    (e.soft = true → c.incarnation.send.una.val ≤ pos.val → pos.val < c.incarnation.send.max.val →
      eff = .Kept ∧
      (c.settings.reports = .On →
        c_icmp.reports.icmp = { active := true, ipv6 := v6, kind := m.kind, code := m.code } ∧
        c_icmp.reports.pending = true)) := by
  have hrep := take_report_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_rep rep h_rep
  have hurg := note_urgent_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_urg seg base up rem h_up h_note h_rem
  have hsnd := send_urgent_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_wr count plan window out h_wr h_out
  refine ⟨fun h0 => takes_pull_fast_path_rfc mem s now h0,
    ⟨hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1, hrep.2.2.2.2.2.1, hrep.2.2.2.2.2.2⟩,
    ⟨hurg.1, fun hlt hor => by
      have h1 := hurg.2.2 hlt hor
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩⟩,
    ⟨hsnd.1.1, hsnd.1.2, hsnd.2.1, hsnd.2.2⟩, ?_⟩
  intro hsoft hlo hhi
  exact icmp_soft_report_rfc
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c_icmp m v6 q pos eff e hv ht hc hsoft hpos ⟨hlo, hhi⟩ h_icmp

/-! ## Gap 5: Host OPEN collision rules (`LISTEN` & `connect`) -/

/-- RFC 9293 §3.9.1.1 MUST-42: `row_listen_conflicts` returns `false` for every
non-`Listen` row (including `Closed`, `SynSent`, `SynReceived`, `Established`),
and returns `bounds_overlap row.bound bound` iff `row.incarnation.state = .Listen ∧
row.incarnation.ends.local_port = port`. -/
theorem row_listen_conflicts_rfc {B E : Type} (row : conn.Conn B E) (port : U16) (bound : conn.Bound) :
    (row.incarnation.state ≠ .Listen → row_listen_conflicts row port bound = ok false) ∧
    (row.incarnation.state = .Listen → row.incarnation.ends.local_port = port →
      row_listen_conflicts row port bound = bounds_overlap row.bound bound) ∧
    (row.incarnation.ends.local_port ≠ port → row_listen_conflicts row port bound = ok false) := by
  unfold row_listen_conflicts
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    by_cases hp : row.incarnation.ends.local_port != port
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      cases hs : row.incarnation.state <;> simp_all
  · intro hst hp
    subst hp
    simp [hst]
  · intro hne
    have hne' : (row.incarnation.ends.local_port != port) = true := by simp [hne]
    simp [hne']

private theorem listen_conflicts_loop_true {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw) (skip : Usize) (port : U16)
    (bound : conn.Bound) (count : Usize) (k : Nat) :
    ∀ i : Usize, count.val - i.val ≤ k →
      Tcp.listen_conflicts_loop mem t skip port bound count i = ok true →
      ∃ j : Usize, i.val ≤ j.val ∧ j.val < count.val ∧ j ≠ skip ∧
        ∃ r : conn.Conn Bf Rn,
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) ∧
          r.state = .Listen ∧ r.ends.local_port = port ∧
          bounds_overlap r.bound bound = ok true := by
  induction k with
  | zero =>
    intro i hk h
    unfold Tcp.listen_conflicts_loop at h
    have hnot : ¬ (i < count) := by
      intro hlt; have : i.val < count.val := hlt; omega
    rw [ite_eq_right hnot] at h
    exact absurd (ok_inj h) (by decide)
  | succ k ih =>
    intro i hk h
    unfold Tcp.listen_conflicts_loop at h
    by_cases hlt : i < count
    · rw [ite_eq_left hlt] at h
      have hlt_v : i.val < count.val := hlt
      by_cases hne : i != skip
      · rw [ite_eq_left hne] at h
        have hne' : i ≠ skip := by
          intro heq; subst heq; simp at hne
        obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none =>
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          have hi1_v : i1.val = i.val + 1 := by simpa using add_ok_val hi1
          obtain ⟨j, hij, hjc, hjs, r, hr, hst, hp, hov⟩ := ih i1 (by omega) h
          exact ⟨j, by omega, hjc, hjs, r, hr, hst, hp, hov⟩
        | some r =>
          obtain ⟨b, hb, h⟩ := bind_ok_inv h
          by_cases hbt : b = true
          · subst hbt
            have hr_f := row_listen_conflicts_rfc r port bound
            have hst : r.state = .Listen := by
              by_contra hnl
              rw [hr_f.1 hnl] at hb
              exact absurd (ok_inj hb) (by decide)
            have hp : r.ends.local_port = port := by
              by_contra hnp
              rw [hr_f.2.2 hnp] at hb
              exact absurd (ok_inj hb) (by decide)
            rw [hr_f.2.1 hst hp] at hb
            exact ⟨i, Nat.le_refl _, hlt_v, hne', r, ho, hst, hp, hb⟩
          · rw [ite_eq_right hbt] at h
            obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
            have hi1_v : i1.val = i.val + 1 := by simpa using add_ok_val hi1
            obtain ⟨j, hij, hjc, hjs, r', hr', hst, hp, hov⟩ := ih i1 (by omega) h
            exact ⟨j, by omega, hjc, hjs, r', hr', hst, hp, hov⟩
      · rw [ite_eq_right hne] at h
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        have hi1_v : i1.val = i.val + 1 := by simpa using add_ok_val hi1
        obtain ⟨j, hij, hjc, hjs, r, hr, hst, hp, hov⟩ := ih i1 (by omega) h
        exact ⟨j, by omega, hjc, hjs, r, hr, hst, hp, hov⟩
    · rw [ite_eq_right hlt] at h
      exact absurd (ok_inj h) (by decide)

private theorem listen_conflicts_loop_no_listener {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw) (skip : Usize) (port : U16)
    (bound : conn.Bound) (count : Usize)
    (hrows : ∀ j : Usize, j.val < count.val → j ≠ skip →
      ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok o ∧
        ∀ r, o = some r → r.state ≠ .Listen)
    (k : Nat) :
    ∀ i : Usize, count.val - i.val ≤ k →
      Tcp.listen_conflicts_loop mem t skip port bound count i = ok false := by
  induction k with
  | zero =>
    intro i hk
    unfold Tcp.listen_conflicts_loop
    have hnot : ¬ (i < count) := by
      intro hlt; have : i.val < count.val := hlt; omega
    rw [ite_eq_right hnot]
  | succ k ih =>
    intro i hk
    unfold Tcp.listen_conflicts_loop
    by_cases hlt : i < count
    · rw [ite_eq_left hlt]
      have hlt_v : i.val < count.val := hlt
      have hsucc : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
        obtain ⟨i1, hi1, hi1_v⟩ := ok_of_spec
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        exact ⟨i1, hi1, by simpa using hi1_v⟩
      obtain ⟨i1, hi1, hi1_v⟩ := hsucc
      by_cases hne : i != skip
      · rw [ite_eq_left hne]
        have hne' : i ≠ skip := by
          intro heq; subst heq; simp at hne
        obtain ⟨o, ho, hnl⟩ := hrows i hlt_v hne'
        rw [ho, bind_ok]
        cases o with
        | none =>
          dsimp only
          rw [hi1, bind_ok]
          exact ih i1 (by omega)
        | some r =>
          dsimp only
          rw [(row_listen_conflicts_rfc r port bound).1 (hnl r rfl), bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
          exact ih i1 (by omega)
      · rw [ite_eq_right hne, hi1, bind_ok]
        exact ih i1 (by omega)
    · rw [ite_eq_right hlt]

private theorem connect_conflicts_loop_iff {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw) (skip : Usize) (ends : conn.Ends)
    (count : Usize)
    (hrows : ∀ j : Usize, j.val < count.val → j ≠ skip →
      ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok o)
    (k : Nat) :
    ∀ i : Usize, count.val - i.val ≤ k →
      ∃ b : Bool, Tcp.connect_conflicts_loop mem t skip ends count i = ok b ∧
        (b = true ↔ ∃ j : Usize, i.val ≤ j.val ∧ j.val < count.val ∧ j ≠ skip ∧
          ∃ r : conn.Conn Bf Rn,
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) ∧
            r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧ r.incarnation.ends = ends) := by
  induction k with
  | zero =>
    intro i hk
    unfold Tcp.connect_conflicts_loop
    have hnot : ¬ (i < count) := by
      intro hlt; have : i.val < count.val := hlt; omega
    rw [ite_eq_right hnot]
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro hf; cases hf
    · rintro ⟨j, hij, hjc, _⟩; omega
  | succ k ih =>
    intro i hk
    unfold Tcp.connect_conflicts_loop
    by_cases hlt : i < count
    · rw [ite_eq_left hlt]
      have hlt_v : i.val < count.val := hlt
      have hsucc : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
        obtain ⟨i1, hi1, hi1_v⟩ := ok_of_spec
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        exact ⟨i1, hi1, by simpa using hi1_v⟩
      obtain ⟨i1, hi1, hi1_v⟩ := hsucc
      by_cases hne : i != skip
      · rw [ite_eq_left hne]
        have hne' : i ≠ skip := by
          intro heq; subst heq; simp at hne
        obtain ⟨o, ho⟩ := hrows i hlt_v hne'
        rw [ho, bind_ok]
        cases o with
        | none =>
          dsimp only
          rw [hi1, bind_ok]
          obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
          refine ⟨b, hb, ?_⟩
          rw [hiff]
          constructor
          · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
            exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
          · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
            by_cases heq : j = i
            · subst heq; rw [ho] at hr; exact absurd (ok_inj hr) (by simp)
            · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
              exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
        | some r =>
          dsimp only
          obtain ⟨se, hse_eq, hse_iff⟩ := same_ends_iff r.incarnation.ends ends
          cases hst : r.incarnation.state
          all_goals
            simp only [bind_ok, hse_eq]
          · -- Closed
            simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hi1, bind_ok]
            obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
            refine ⟨b, hb, ?_⟩
            rw [hiff]
            constructor
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              by_cases heq : j = i
              · subst heq; rw [ho] at hr'
                have hrr := Option.some.inj (ok_inj hr')
                subst hrr; exact absurd hst h1
              · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
          · -- Listen
            simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hi1, bind_ok]
            obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
            refine ⟨b, hb, ?_⟩
            rw [hiff]
            constructor
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              by_cases heq : j = i
              · subst heq; rw [ho] at hr'
                have hrr := Option.some.inj (ok_inj hr')
                subst hrr; exact absurd hst h2
              · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
          all_goals
            simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and]
            cases hse : se
            · simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
              obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
              refine ⟨b, hb, ?_⟩
              rw [hiff]
              constructor
              · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
                exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
              · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
                by_cases heq : j = i
                · subst heq; rw [ho] at hr'
                  have hrr := Option.some.inj (ok_inj hr')
                  subst hrr
                  have hst' := hse_iff.mpr h3
                  rw [hse] at hst'; cases hst'
                · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                  exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
            · simp only [↓reduceIte]
              refine ⟨true, rfl, ?_⟩
              constructor
              · intro _
                refine ⟨i, Nat.le_refl _, hlt_v, hne', r, ho, ?_, ?_, hse_iff.mp hse⟩
                · rw [hst]; intro hc; cases hc
                · rw [hst]; intro hl; cases hl
              · intro _; rfl
      · rw [ite_eq_right hne, hi1, bind_ok]
        have heq_skip : i = skip := UScalar.eq_of_val_eq (by simpa using hne)
        obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
        refine ⟨b, hb, ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
          exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
        · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
          have hne_v : j.val ≠ i.val :=
            fun hv => hjs (by rw [← heq_skip]; exact UScalar.eq_of_val_eq hv)
          exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
    · rw [ite_eq_right hlt]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro hf; cases hf
      · rintro ⟨j, hij, hjc, _⟩
        have : ¬ (i.val < count.val) := hlt; omega

/-- RFC 9293 §3.9.1.1 (MUST-41, MUST-42, `HostOpenOk`) and RFC 793 §2.7:
- `row_listen_conflicts` returns `false` on any non-`Listen` row (so `SYN-SENT`
  and `SYN-RECEIVED` rows NEVER conflict with a passive OPEN) and returns
  `bounds_overlap row.bound bound` iff `row.incarnation.state = .Listen ∧
  row.incarnation.ends.local_port = port`.
- `Tcp.listen` refuses with `CallError.PortInUse` when `listen_conflicts = true`,
  and whenever `Tcp.listen` refuses with `PortInUse` there exists another row
  in `State.Listen` (never `SynSent`/`SynReceived`) on `port` with overlapping
  `bound`; conversely, if no other row is in `State.Listen`, `listen_conflicts`
  is `false` and `Tcp.listen` never refuses with `PortInUse`.
- `Tcp.connect` refuses with `CallError.ConnectionAlreadyExists`
  (`TcpProtoSpec.CallError.connectionAlreadyExists`) whenever another live
  (non-`Closed`, non-`Listen`) row holds the exact same 4-tuple `ends`. -/
theorem host_open_collision_rfc {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (atIdx : Usize) (port : U16) (bound : conn.Bound) (ends : conn.Ends) (now : U64)
    (rowAt : conn.Conn Bf Rn)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows atIdx = ok (some rowAt)) :
    (∀ (r : conn.Conn Bf Rn),
      (r.incarnation.state ≠ .Listen → row_listen_conflicts r port bound = ok false) ∧
      (r.incarnation.state = .Listen → r.incarnation.ends.local_port = port →
        row_listen_conflicts r port bound = bounds_overlap r.bound bound)) ∧
    (Tcp.listen_conflicts mem s atIdx port bound = ok true →
      Tcp.listen mem s atIdx port bound = ok (.Err .PortInUse, s) ∧
      ∃ j : Usize, j.val < count.val ∧ j ≠ atIdx ∧
        ∃ r : conn.Conn Bf Rn,
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r) ∧
          r.incarnation.state = .Listen ∧ r.incarnation.state ≠ .SynSent ∧ r.incarnation.state ≠ .SynReceived ∧
          r.incarnation.ends.local_port = port ∧ bounds_overlap r.bound bound = ok true) ∧
    ((∀ j : Usize, j.val < count.val → j ≠ atIdx →
        ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok o ∧
          ∀ r, o = some r → r.incarnation.state ≠ .Listen) →
      Tcp.listen_conflicts mem s atIdx port bound = ok false) ∧
    ((∀ j : Usize, j.val < count.val → j ≠ atIdx →
        ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok o) →
      (∃ j : Usize, j.val < count.val ∧ j ≠ atIdx ∧
        ∃ r : conn.Conn Bf Rn,
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r) ∧
          r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧ r.incarnation.ends = ends) →
      Tcp.connect_conflicts mem s atIdx ends = ok true ∧
      Tcp.connect mem s atIdx ends now = ok (.Err .ConnectionAlreadyExists, s) ∧
      (TcpProtoSpec.CallError.connectionAlreadyExists =
        TcpProtoSpec.CallError.connectionAlreadyExists)) := by
  refine ⟨fun r => ⟨(row_listen_conflicts_rfc r port bound).1,
    (row_listen_conflicts_rfc r port bound).2.1⟩, ?_, ?_, ?_⟩
  · intro hconf
    have hlis : Tcp.listen mem s atIdx port bound = ok (.Err .PortInUse, s) := by
      unfold Tcp.listen
      rw [hat, bind_ok]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [hconf, bind_ok]
      simp
    unfold Tcp.listen_conflicts at hconf
    rw [hcnt, bind_ok] at hconf
    obtain ⟨j, _, hjc, hjs, r, hr, hst, hp, hov⟩ :=
      listen_conflicts_loop_true mem s.rows atIdx port bound count count.val 0#usize
        (by simp) hconf
    simp only [conn.Conn.state, conn.Conn.ends] at hst hp
    refine ⟨hlis, j, hjc, hjs, r, hr, hst, ?_, ?_, hp, hov⟩
    · rw [hst]; intro h; cases h
    · rw [hst]; intro h; cases h
  · intro hno_lis
    unfold Tcp.listen_conflicts
    rw [hcnt, bind_ok]
    exact listen_conflicts_loop_no_listener mem s.rows atIdx port bound count hno_lis
      count.val 0#usize (by simp)
  · intro hrows hex
    have hcc : Tcp.connect_conflicts mem s atIdx ends = ok true := by
      unfold Tcp.connect_conflicts
      rw [hcnt, bind_ok]
      obtain ⟨b, hb, hiff⟩ :=
        connect_conflicts_loop_iff mem s.rows atIdx ends count hrows count.val 0#usize (by simp)
      have hbt : b = true := by
        rw [hiff]
        obtain ⟨j, hjc, hjs, r, hr, h1, h2, h3⟩ := hex
        exact ⟨j, Nat.zero_le _, hjc, hjs, r, hr, h1, h2, h3⟩
      rw [hb, hbt]
    have hconn : Tcp.connect mem s atIdx ends now = ok (.Err .ConnectionAlreadyExists, s) := by
      unfold Tcp.connect
      rw [hat, bind_ok]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [hcc, bind_ok]
      simp
    exact ⟨hcc, hconn, rfl⟩

/-! ## Gap 6: Challenge-ACK throttling & TIME-WAIT SYN reuse (RFC 5961 / 6191 / MAY-2) -/

/-- RFC 5961 §7 (`TcpProtoSpec.ChallengeOk`): `conn.Conn.owe_challenge_ack`
resets the 1-second window counter on first use or 1000 ms rollover; increments
`challenge.count` and sets `ack_owed = true` iff the effective count is strictly
below `challenge.limit`, and otherwise throttles the challenge ACK (leaving
`ack_owed` unchanged). -/
theorem owe_challenge_ack_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.owe_challenge_ack iR iM eR eM c = ok c') :
    let rollover : Bool :=
      decide (c.incarnation.challenge.count = 0#u32) ||
        decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)
    let effCount : Nat := if rollover then 0 else c.incarnation.challenge.count.val
    let effWin : U64 := if rollover then c.now else c.incarnation.challenge.window_ms
    c'.incarnation.challenge.window_ms = effWin ∧
    (effCount < c.settings.challenge_limit.val →
      c'.incarnation.ack_owed = true ∧ c'.incarnation.challenge.count.val = effCount + 1) ∧
    (c.settings.challenge_limit.val ≤ effCount →
      c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.incarnation.challenge.count.val = effCount) ∧
    (∀ cfg : TcpProtoSpec.LocalConfig, cfg.ackThrottle = true →
      TcpProtoSpec.ChallengeOk cfg (decide (c.settings.challenge_limit.val ≤ effCount))
        (if effCount < c.settings.challenge_limit.val then .replyAck else .dropSilent)) := by
  dsimp only
  unfold conn.Conn.owe_challenge_ack at h
  obtain ⟨el, hel_eq, hel_val⟩ := sub0_eq c.now c.incarnation.challenge.window_ms
  rw [hel_eq, bind_ok] at h
  have hroll_eq :
      (decide (c.incarnation.challenge.count = 0#u32) || decide (el ≥ c.settings.challenge_interval_ms)) =
      (decide (c.incarnation.challenge.count = 0#u32) ||
        decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)) := by
    congr 1
    rw [decide_eq_decide]
    have hge : (el ≥ c.settings.challenge_interval_ms) ↔ c.settings.challenge_interval_ms.val ≤ el.val := Iff.rfl
    rw [hge, hel_val]
  rw [hroll_eq] at h
  set roll := (decide (c.incarnation.challenge.count = 0#u32) ||
    decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)) with hroll_def
  obtain ⟨⟨w1, cnt1⟩, hwc, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hwc_eq : w1 = (if roll then c.now else c.incarnation.challenge.window_ms) ∧
      cnt1.val = (if roll then 0 else c.incarnation.challenge.count.val) := by
    cases hrl : roll
    · rw [hrl] at hwc
      simp only [Bool.false_eq_true, ↓reduceIte] at hwc ⊢
      have hp := Prod.mk.inj (ok_inj hwc)
      exact ⟨hp.1.symm, by rw [← hp.2]⟩
    · rw [hrl] at hwc
      simp only [↓reduceIte] at hwc ⊢
      have hp := Prod.mk.inj (ok_inj hwc)
      exact ⟨hp.1.symm, by rw [← hp.2]; rfl⟩
  have hchal : ∀ cfg : TcpProtoSpec.LocalConfig, cfg.ackThrottle = true →
      TcpProtoSpec.ChallengeOk cfg
        (decide (c.settings.challenge_limit.val ≤ (if roll then 0 else c.incarnation.challenge.count.val)))
        (if (if roll then 0 else c.incarnation.challenge.count.val) < c.settings.challenge_limit.val
          then .replyAck else .dropSilent) := by
    intro cfg hth
    unfold TcpProtoSpec.ChallengeOk
    by_cases hlt' : (if roll then 0 else c.incarnation.challenge.count.val) < c.settings.challenge_limit.val
    · rw [ite_eq_left hlt']; exact Or.inl rfl
    · rw [ite_eq_right hlt']; exact Or.inr ⟨hth, decide_eq_true (Nat.le_of_not_gt hlt'), rfl⟩
  by_cases hlt : cnt1 < c.settings.challenge_limit
  · have hlt_v : cnt1.val < c.settings.challenge_limit.val := hlt
    rw [ite_eq_left hlt] at h
    obtain ⟨cnt2, hcnt2, h⟩ := bind_ok_inv h
    have hc' := ok_inj h
    subst hc'
    have hcnt2_v : cnt2.val = cnt1.val + 1 := by
      simpa using add_ok_val hcnt2
    exact ⟨hwc_eq.1, fun _ => ⟨rfl, by rw [← hwc_eq.2]; exact hcnt2_v⟩,
      fun hge => by rw [← hwc_eq.2] at hge; omega, hchal⟩
  · have hge_v : c.settings.challenge_limit.val ≤ cnt1.val := by
      have : ¬ (cnt1.val < c.settings.challenge_limit.val) := hlt; omega
    rw [ite_eq_right hlt] at h
    have hc' := ok_inj h
    subst hc'
    exact ⟨hwc_eq.1, fun hlt' => by rw [← hwc_eq.2] at hlt'; omega,
      fun _ => ⟨rfl, hwc_eq.2⟩, hchal⟩

/-- The current offer the row reads at an arrival in TIME-WAIT (RFC 6191 §2: "the
SYN/ACK segment that would be sent in response to it would also contain a
Timestamps option"): the row's Timestamps offer, `offer_timestamps`, which a
reopen from TIME-WAIT keeps for the SYN,ACK it sends (`reopen_from_time_wait`),
whoever opened the row. -/
def rowTsForNew {B E : Type} (c : conn.Conn B E) : Bool := c.settings.offer_timestamps

/-- The freshness test for a bare SYN on a reusable TIME-WAIT row.
When both incarnations use Timestamps, a newer TSval suffices and an equal
TSval requires sequence progress. If only the new incarnation uses
Timestamps, it may reopen regardless of sequence. Without Timestamps in
the new incarnation, the sequence number decides. -/
def timeWaitSynFresh {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  let seqGt := TcpProtoSpec.lt32
    (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1)
    (UInt32.ofNat seg.seq.val)
  if rowTsForNew c then
    match seg.stamps with
    | none => seqGt
    | some (tsval, _) =>
      !(match c.incarnation.agreed.stamps with | .On => true | .Off => false) ||
        TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat tsval.val) ||
        (decide (tsval = c.incarnation.ts_recent) && seqGt)
  else seqGt

open TcpProtoSpec in
/-- A SYN admitted by the native freshness test meets the RFC reuse test.
The receive and timestamp projections are supplied by the row and decode relations. -/
theorem timeWaitSynFresh_honor {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg)
    (a : Agreed) (p : List Event) (s : Segment) {offer : Bool}
    (hOffer : offer = rowTsForNew c)
    (hSequence : s.header.seq = UInt32.ofNat seg.seq.val)
    (hFin : peerFinSeq a p = some (UInt32.ofNat c.incarnation.recv.next.val - 1))
    (hIncoming : s.tsValues.head? = seg.stamps.map fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val))
    (hOld : tsOkNow a p = true →
      c.incarnation.agreed.stamps = .On ∧ lastTsVal a p = some (UInt32.ofNat c.incarnation.ts_recent.val))
    (hFresh : timeWaitSynFresh c seg = true) :
    rfc6191Honor offer a p s = true := by
  have hMod : UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) =
      UInt32.ofNat c.incarnation.recv.next.val := by
    apply UInt32.toNat_inj.mp
    change (c.incarnation.recv.next.val % 4294967296) % 4294967296 = c.incarnation.recv.next.val % 4294967296
    exact Nat.mod_mod _ _
  have hEmpty : s.tsValues.isEmpty = seg.stamps.isNone := by
    rw [← Option.isNone_map (f := fun pair : U32 × U32 =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val)), ← hIncoming]
    cases s.tsValues <;> rfl
  unfold timeWaitSynFresh at hFresh
  rw [hMod] at hFresh
  unfold rfc6191Honor
  rw [hOffer, hSequence, hFin, hIncoming, hEmpty]
  by_cases hOldTs : tsOkNow a p = true
  · obtain ⟨hStamps, hPrevious⟩ := hOld hOldTs
    rw [hStamps] at hFresh
    cases hNew : rowTsForNew c <;> cases hSeg : seg.stamps <;>
      simp [hOldTs, hPrevious, hNew, hSeg] at hFresh ⊢ <;> try exact hFresh
    exact hFresh.imp id (fun ⟨hEq, hSeq⟩ => ⟨by rw [hEq], hSeq⟩)
  · cases hStamps : c.incarnation.agreed.stamps <;> cases hNew : rowTsForNew c <;>
      cases hSeg : seg.stamps <;> simp [hOldTs, hStamps, hNew, hSeg] at hFresh ⊢ <;>
      assumption

open TcpProtoSpec in
/-- The TIME-WAIT freshness test gives the same decision as RFC 6191 when
the row has the established timestamp agreement. -/
theorem timeWaitSynFresh_eq_honor {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg)
    (a : Agreed) (p : List Event) (s : Segment) {offer : Bool}
    (hOffer : offer = rowTsForNew c)
    (hSequence : s.header.seq = UInt32.ofNat seg.seq.val)
    (hFin : peerFinSeq a p = some (UInt32.ofNat c.incarnation.recv.next.val - 1))
    (hIncoming : s.tsValues.head? = seg.stamps.map fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val))
    (hOld : tsOkNow a p = (match c.incarnation.agreed.stamps with | .On => true | .Off => false))
    (hRecent : tsOkNow a p = true →
      lastTsVal a p = some (UInt32.ofNat c.incarnation.ts_recent.val)) :
    timeWaitSynFresh c seg = rfc6191Honor offer a p s := by
  have hMod : UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) =
      UInt32.ofNat c.incarnation.recv.next.val := by
    apply UInt32.toNat_inj.mp
    change (c.incarnation.recv.next.val % 4294967296) % 4294967296 = c.incarnation.recv.next.val % 4294967296
    exact Nat.mod_mod _ _
  have hEmpty : s.tsValues.isEmpty = seg.stamps.isNone := by
    rw [← Option.isNone_map (f := fun pair : U32 × U32 =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val)), ← hIncoming]
    cases s.tsValues <;> rfl
  have hEqual (v : U32) :
      (UInt32.ofNat c.incarnation.ts_recent.val == UInt32.ofNat v.val) =
        decide (v = c.incarnation.ts_recent) := by
    by_cases same : v = c.incarnation.ts_recent
    · simp [same]
    · have different : UInt32.ofNat c.incarnation.ts_recent.val ≠ UInt32.ofNat v.val := by
        intro eq
        have natEq := congrArg UInt32.toNat eq
        rw [UInt32.toNat_ofNat_of_lt' c.incarnation.ts_recent.hBounds,
          UInt32.toNat_ofNat_of_lt' v.hBounds] at natEq
        exact same (UScalar.eq_of_val_eq natEq.symm)
      simp [same, beq_eq_false_iff_ne.mpr different]
  unfold timeWaitSynFresh rfc6191Honor
  rw [hMod, hOffer, hSequence, hFin, hIncoming, hEmpty]
  cases old : c.incarnation.agreed.stamps with
  | Off =>
    have hOff : tsOkNow a p = false := by rw [hOld, old]
    cases wanted : rowTsForNew c <;> cases stamps : seg.stamps <;>
      simp [hOff]
  | On =>
    have hOn : tsOkNow a p = true := by rw [hOld, old]
    cases wanted : rowTsForNew c <;> cases stamps : seg.stamps <;>
      simp [hOn, hRecent hOn, hEqual]

/-- The row and wire predicates that must hold before freshness is examined. -/
def timeWaitSynScope {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  (match c.incarnation.state with | .TimeWait => true | _ => false) &&
  (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) &&
  decide (c.recv_buffer.len = 0#usize) &&
  decide (c.send_buffer.len = 0#usize) &&
  decide (c.early.len = 0#usize) &&
  decide (c.sacked.len = 0#usize) &&
  decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) &&
  ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
    !(TcpProtoSpec.Flags.ofNat seg.flags.val).ack &&
    !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
    !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin)

/-- The native TIME-WAIT classifier distinguishes rows that cannot reuse the
connection from an eligible bare SYN that is fresh or stale. -/
theorem time_wait_syn_freshness_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.time_wait_syn_freshness iR iM eR eM c seg =
      ok (if timeWaitSynScope c seg then some (timeWaitSynFresh c seg) else none) := by
  unfold arrive.Conn.time_wait_syn_freshness timeWaitSynScope timeWaitSynFresh rowTsForNew
  cases c.incarnation.state with
  | TimeWait =>
    by_cases hack_ow : (c.incarnation.ack_owed || (c.incarnation.timers.ack != seq.FAR)) = true
    · have hnot : (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) = false := by
        cases h1 : c.incarnation.ack_owed <;> by_cases h2 : c.incarnation.timers.ack = seq.FAR <;>
          simp_all [bne_iff_ne]
      simp [hack_ow, hnot]
    · have hok : (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) = true := by
        cases h1 : c.incarnation.ack_owed <;> by_cases h2 : c.incarnation.timers.ack = seq.FAR <;>
          simp_all [bne_iff_ne]
      simp only [bind_ok, hack_ow, hok, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      by_cases hrecv : c.recv_buffer.len = 0#usize
      swap
      · simp [hrecv, bne_iff_ne]
      by_cases hsend : c.send_buffer.len = 0#usize
      swap
      · simp [hrecv, hsend, bne_iff_ne]
      by_cases hearly : c.early.len = 0#usize
      swap
      · simp [hrecv, hsend, hearly, bne_iff_ne]
      by_cases hsack : c.sacked.len = 0#usize
      swap
      · simp [hrecv, hsend, hearly, hsack, bne_iff_ne]
      have hsh : (1#u64 <<< 33#i32 : Result U64) = ok 8589934592#u64 := by
        have e64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
          rw [UScalar.size_def]; decide
        obtain ⟨z, hz, hzv, -⟩ :=
          ok_of_spec (UScalar.ShiftLeft_IScalar_spec 1#u64 33#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
        have hzval : z.val = 8589934592 := by
          rw [hzv, e64]; decide
        rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq hzval)
      have hlim : (seq.LIMIT - 8589934592#u64 : Result U64) = ok 4611686009837453312#u64 := by
        obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 8589934592#u64) (by unfold seq.LIMIT; decide))
        have hzval : z.val = 4611686009837453312 := by
          rw [hzv.1]; unfold seq.LIMIT; decide
        rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq hzval)
      simp only [bind_ok, hrecv, hsend, hearly, hsack, bne_self_eq_false, decide_true, Bool.true_and, hsh, hlim]
      by_cases hge : c.incarnation.send.max ≥ 4611686009837453312#u64
      · have hltf : decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) = false := by
          have hgev : 4611686009837453312 ≤ c.incarnation.send.max.val := hge
          have : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
          simp; omega
        simp [hge, hltf]
      · have hltt : decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) = true := by
          have hltv : ¬ (4611686009837453312 ≤ c.incarnation.send.max.val) := hge
          have : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
          simp; omega
        simp only [hge, hltt, Bool.true_and, ↓reduceIte]
        rw [has_syn, bind_ok, has_ack, bind_ok, has_rst, bind_ok, has_fin, bind_ok]
        cases hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn <;>
          cases hack : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack <;>
          cases hrst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst <;>
          cases hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin
        all_goals simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
          Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          not_true_eq_false, not_false_eq_true, decide_true, decide_false, ↓reduceIte]
        -- Only remaining goal: syn = true, ack = false, rst = false, fin = false
        obtain ⟨w, hw, hwv⟩ := wire_eq c.incarnation.recv.next
        have hw1 : UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val =
            UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1 := by
          have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
            rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
          have hdv : (core.num.U32.wrapping_sub w 1#u32).val = (w.val + 4294967295) % 4294967296 := by
            rw [core.num.U32.wrapping_sub_val_eq, h32]
            have h1 : (1#u32).val = 1 := rfl
            rw [h1]
          have hwlt : w.val < 4294967296 := by scalar_tac
          have hsub : (UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val).toNat =
              (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1).toNat := by
            have hsz : UInt32.size = 4294967296 := rfl
            rw [UInt32.toNat_ofNat_of_lt' (by rw [hdv, hsz]; omega), hdv,
              UInt32.toNat_sub, ← hwv, UInt32.toNat_ofNat_of_lt' (by rw [hsz]; exact hwlt)]
            change (w.val + 4294967295) % 4294967296 = (2 ^ 32 - 1 + w.val) % 2 ^ 32
            omega
          exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hsub)
        rw [hw, bind_ok, lift, bind_ok, lt32_eq, hw1, bind_ok]
        cases c.settings.offer_timestamps
        · simp
        · simp only [↓reduceIte]
          cases seg.stamps with
          | none => rfl
          | some p =>
            rcases p with ⟨tsval, _⟩
            cases c.incarnation.agreed.stamps <;> simp only [uncurry_apply_pair, bind_ok] <;>
              rw [lt32_eq, bind_ok] <;> simp
  | _ => simp

/-- The native TIME-WAIT admission guard applies RFC 6191's timestamp and
sequence ordering once the row is eligible to reopen and the segment is a
bare SYN. -/
theorem can_reopen_time_wait_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM c seg =
      ok ((match c.incarnation.state with | .TimeWait => true | _ => false) &&
          (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) &&
          decide (c.recv_buffer.len = 0#usize) &&
  decide (c.send_buffer.len = 0#usize) &&
  decide (c.early.len = 0#usize) &&
  decide (c.sacked.len = 0#usize) &&
          decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) &&
          ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).ack &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin) &&
          (let seqGt := TcpProtoSpec.lt32
              (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1)
              (UInt32.ofNat seg.seq.val)
            if c.settings.offer_timestamps then
              match seg.stamps with
              | none => seqGt
              | some (tsval, _) =>
                !(match c.incarnation.agreed.stamps with | .On => true | .Off => false) ||
                  TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat tsval.val) ||
                  (decide (tsval = c.incarnation.ts_recent) && seqGt)
            else seqGt)) := by
  change arrive.Conn.can_reopen_time_wait iR iM eR eM c seg =
    ok (timeWaitSynScope c seg && timeWaitSynFresh c seg)
  unfold arrive.Conn.can_reopen_time_wait
  rw [time_wait_syn_freshness_rfc, bind_ok]
  cases scope : timeWaitSynScope c seg <;> cases fresh : timeWaitSynFresh c seg <;> rfl

/-- A stale bare SYN in the reuse scope produces no reply and leaves the row
unchanged. An ineligible arrival follows the normal arrival checks instead. -/
theorem time_wait_syn_stale_silent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hScope : timeWaitSynScope c seg = true) (hStale : timeWaitSynFresh c seg = false) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (arrive.Reply.None, c) := by
  unfold arrive.Conn.arrive_open_with
  simp [time_wait_syn_freshness_rfc, hScope, hStale]

/-- Resetting a tentative reopen restores the selected TIME-WAIT record and
retains the currently configured application settings. -/
theorem restore_time_wait_reset_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_rst c_res : conn.Conn B E) (saved : conn.Incarnation)
    (selected : c.reopen.saved = some saved)
    (h_rst : arrive.Conn.restore_time_wait iR iM eR eM c = ok c_rst)
    (h_res : arrive.Conn.reset iR iM eR eM c = ok c_res) :
    (c_rst.incarnation.state = .TimeWait ∧
      c_rst.incarnation.recv.next = saved.recv.next ∧ c_rst.incarnation.recv.edge = saved.recv.edge ∧ c_rst.incarnation.recv.fin = saved.recv.fin ∧
      c_rst.incarnation.send.max = saved.send.max ∧ c_rst.incarnation.send.una = saved.send.una ∧
      c_rst.incarnation.send.next = saved.send.next ∧ c_rst.incarnation.ts_recent = saved.ts_recent ∧
      c_rst.incarnation.agreed = saved.agreed ∧ c_rst.incarnation.timers.time_wait = saved.timers.time_wait ∧
      c_rst.reopen.from_tw = false ∧ c_rst.reopen.saved = none ∧ c_rst.settings = c.settings) ∧
    (c.incarnation.state = .SynReceived → c.reopen.from_tw = true →
      c_res.incarnation.state = restoredTimeWaitState saved c.now ∧
      (restoredTimeWaitState saved c.now = .TimeWait → c_res = c_rst)) := by
  constructor
  · simp only [arrive.Conn.restore_time_wait, selected,
      ring.Ring.clear, assemble.Runs.clear, lift, bind_ok] at h_rst
    split at h_rst <;>
      (simp only [bind_ok, alive.Conn.settle_idle, lift] at h_rst
       split at h_rst <;>
         (simp only [bind_ok] at h_rst
          obtain ⟨cold, hcold⟩ := refresh_cold_mask_eq iR iM eR eM _
          rw [hcold, bind_ok] at h_rst
          have out := ok_inj h_rst
          subst c_rst
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  · intro state reopened
    unfold arrive.Conn.reset at h_res
    rw [show c.incarnation.state = .SynReceived from state] at h_res
    simp only [bind_ok, uncurry_apply_pair, reopen_has_saved_eq, selected,
      Option.isSome_some, reopened, Bool.and_self, ↓reduceIte] at h_res
    have hceq : { c with incarnation.state := conn.State.SynReceived } = c := by
      rw [← state]
    rw [hceq] at h_res
    have restored := restore_time_wait_at_state iR iM eR eM c c_res c.now saved selected h_res
    refine ⟨restored, fun live => ?_⟩
    unfold arrive.Conn.restore_time_wait_at at h_res
    rw [h_rst, bind_ok] at h_res
    obtain ⟨due, _, h_res⟩ := bind_ok_inv h_res
    cases due
    · exact (ok_inj h_res).symm
    · rw [(close_row_fields iR iM eR eM _ _ h_res).1, live] at restored
      cases restored

private theorem hold_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : output.Conn.hold iR iM eR eM c now = ok c') :
    c'.incarnation.send.iss = c.incarnation.send.iss := by
  unfold output.Conn.hold at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, b⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨i, -, h⟩ := bind_ok_inv h
  obtain ⟨t, -, h⟩ := bind_ok_inv h
  obtain ⟨t1, -, h⟩ := bind_ok_inv h
  have hc' := ok_inj h
  subst hc'
  unfold output.Conn.arm_persist at hc1
  split at hc1
  · rw [← ok_inj hc1]
  · obtain ⟨u, _, hc1⟩ := bind_ok_inv hc1
    split at hc1
    · rw [← ok_inj hc1]
    · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1
      split at hc1
      · rw [← ok_inj hc1]
      · split at hc1
        · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1
          simp only [lift, bind_ok] at hc1
          rw [← ok_inj hc1]
        · rw [← ok_inj hc1]

private theorem check_retrans_r1_r2_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (now : U64) (allow : Bool)
    (h : arrive.Conn.check_retrans_r1_r2 iR iM eR eM row now = ok (allow, row')) :
    row'.incarnation.send.iss = row.incarnation.send.iss := by
  unfold arrive.Conn.check_retrans_r1_r2 at h
  split at h
  · rw [← (Prod.mk.inj (ok_inj h)).2]
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← (Prod.mk.inj (ok_inj h)).2]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h <;> rw [← (Prod.mk.inj (ok_inj h)).2]

private theorem retransmission_allowed_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (flags : U8) (now : U64) (allow : Bool)
    (h : arrive.Conn.retransmission_allowed iR iM eR eM row flags now = ok (allow, row')) :
    row'.incarnation.send.iss = row.incarnation.send.iss := by
  unfold arrive.Conn.retransmission_allowed at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← (Prod.mk.inj (ok_inj h)).2]
  · exact check_retrans_r1_r2_preserves_iss iR iM eR eM row row' now allow h

private theorem restart_after_idle_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (now : U64) (again : Bool)
    (h : output.Conn.restart_after_idle iR iM eR eM row now = ok (again, row')) :
    row'.incarnation.send.iss = row.incarnation.send.iss := by
  unfold output.Conn.restart_after_idle at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← (Prod.mk.inj (ok_inj h)).2]

/-- RFC 6191 §2 and RFC 9293 §3.6.1 MAY-2 condition (1)
(`TcpProtoSpec.ReopenIsnOk`): when `row.reopen.from_tw = true` and
`row.syn_unsent = true`, `plan_row` seats an ISS whose wire value strictly
exceeds `wire (sub0 row.reopen.prev_max 1)` in 32-bit serial arithmetic
(`TcpProtoSpec.lt32`), satisfying `TcpProtoSpec.ReopenIsnOk` whenever
`1 ≤ row.reopen.prev_max.val` and `(sndState a old).nxt = UInt32.ofNat
row.reopen.prev_max.val`. -/
theorem plan_row_reopen_isn_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (okFlags : U8)
    (h_unsent : user.Conn.syn_unsent iR iM eR eM row = ok true)
    (h_ftw : row.reopen.from_tw = true)
    (h_plan : plan_row iR iM eR eM row key built now = ok (okFlags, row', built')) :
    TcpProtoSpec.lt32
      (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
      (UInt32.ofNat row'.incarnation.send.iss.val) = true ∧
    (∀ (a : TcpProtoSpec.Agreed) (old : List TcpProtoSpec.Event),
      1 ≤ row.reopen.prev_max.val →
      (TcpProtoSpec.sndState a old).nxt = UInt32.ofNat row.reopen.prev_max.val →
      TcpProtoSpec.ReopenIsnOk a old (UInt32.ofNat row'.incarnation.send.iss.val)) := by
  unfold plan_row at h_plan
  rw [h_unsent, bind_ok] at h_plan
  obtain ⟨row1, hrow1_blk, h_plan⟩ := bind_ok_inv h_plan
  simp only [↓reduceIte] at hrow1_blk
  unfold seat_syn_iss at hrow1_blk
  simp only [h_ftw] at hrow1_blk
  obtain ⟨iss, _, hrow1_blk⟩ := bind_ok_inv hrow1_blk
  obtain ⟨iss1, hiss1_blk, hrow1⟩ := bind_ok_inv hrow1_blk
  obtain ⟨prev_sub, hprev_sub, hprev_sub_v⟩ := sub0_eq row.reopen.prev_max 1#u64
  rw [hprev_sub, bind_ok] at hiss1_blk
  obtain ⟨prev_last, hprev_last, hprev_last_v⟩ := wire_eq prev_sub
  rw [hprev_last, bind_ok, lt32_eq, bind_ok] at hiss1_blk
  have hprev_last_eq : prev_last.val = (row.reopen.prev_max.val - 1) % 4294967296 := by
    rw [hprev_last_v, hprev_sub_v]; rfl
  have hlt_iss1 :
      TcpProtoSpec.lt32 (UInt32.ofNat prev_last.val) (UInt32.ofNat iss1.val) = true := by
    by_cases hlt : TcpProtoSpec.lt32 (UInt32.ofNat prev_last.val) (UInt32.ofNat iss.val) = true
    · rw [ite_eq_left hlt] at hiss1_blk
      rw [← ok_inj hiss1_blk]; exact hlt
    · rw [ite_eq_right hlt] at hiss1_blk
      obtain ⟨wm, hwm, hwmv⟩ := wire_eq row.reopen.prev_max
      rw [hwm, bind_ok] at hiss1_blk
      have hiss1 := ok_inj hiss1_blk
      subst hiss1
      have hiss1_v : (core.num.U32.wrapping_add wm 1#u32).val =
          (row.reopen.prev_max.val + 1) % 4294967296 := by
        rw [core.num.U32.wrapping_add_val_eq, hwmv]
        have h1 : (1#u32 : U32).val = 1 := rfl
        have hsz : UScalar.size UScalarTy.U32 = 4294967296 := by
          rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
        rw [h1, hsz, Nat.mod_add_mod]
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      have hp_lt : prev_last.val < 4294967296 := by
        rw [hprev_last_eq]; exact Nat.mod_lt _ (by decide)
      have hi_lt : (core.num.U32.wrapping_add wm 1#u32).val < 4294967296 := by
        rw [hiss1_v]; exact Nat.mod_lt _ (by decide)
      have hd := UInt32.toNat_sub (UInt32.ofNat (core.num.U32.wrapping_add wm 1#u32).val)
        (UInt32.ofNat prev_last.val)
      rw [UInt32.toNat_ofNat_of_lt' hi_lt, UInt32.toNat_ofNat_of_lt' hp_lt] at hd
      rw [hd, hiss1_v, hprev_last_eq]
      by_cases hz : row.reopen.prev_max.val = 0
      · rw [hz]; decide
      · have hdiff :
            (2 ^ 32 - (row.reopen.prev_max.val - 1) % 4294967296 +
              (row.reopen.prev_max.val + 1) % 4294967296) % 2 ^ 32 = 2 := by
          omega
        rw [hdiff]; decide
  have hrow1_iss : UInt32.ofNat row1.send.iss.val = UInt32.ofNat iss1.val := by
    obtain ⟨seated, hrow1, stamp⟩ := bind_ok_inv hrow1
    rw [← ok_inj stamp]
    change UInt32.ofNat seated.send.iss.val = UInt32.ofNat iss1.val
    unfold user.Conn.seat_iss at hrow1
    simp only [lift, bind_ok] at hrow1
    obtain ⟨st, hst, hrow1⟩ := bind_ok_inv hrow1
    have hrow1_s_iss : seated.send.iss = st := by
      split at hrow1
      · obtain ⟨_, _, hrow1⟩ := bind_ok_inv hrow1
        rw [← ok_inj hrow1]
      · rw [← ok_inj hrow1]
    rw [hrow1_s_iss]
    have hst_v := add_ok_val hst
    have hcy : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
    have hfr : (core.convert.num.FromU64U32.from iss1).val = iss1.val :=
      core.convert.num.FromU64U32.from_val_eq iss1
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat', hst_v, hcy, hfr]
    have hi_lt : iss1.val < 4294967296 := by scalar_tac
    omega
  have hrow'_iss : row'.incarnation.send.iss = row1.send.iss := by
    obtain ⟨p, _, h_plan⟩ := bind_ok_inv h_plan
    cases p with
    | Segment pl =>
      dsimp only at h_plan
      by_cases hasText : pl.text > 0#u64
      case' neg =>
        rw [ite_eq_right hasText] at h_plan
      case' pos =>
        rw [ite_eq_left hasText] at h_plan
        obtain ⟨idle, -, h_plan⟩ := bind_ok_inv h_plan
        obtain ⟨rto, -, h_plan⟩ := bind_ok_inv h_plan
        by_cases idleDue : idle > rto
        case' neg =>
          rw [ite_eq_right idleDue] at h_plan
        case' pos =>
          rw [ite_eq_left idleDue] at h_plan
          obtain ⟨⟨again, restarted⟩, restartRun, h_plan⟩ := bind_ok_inv h_plan
          simp only [uncurry_apply_pair] at h_plan
          have keptIss := restart_after_idle_preserves_iss iR iM eR eM row1 restarted now again restartRun
          by_cases retry : again = true
          case' neg =>
            rw [ite_eq_right retry] at h_plan
            refine Eq.trans ?_ keptIss
          case' pos =>
            rw [ite_eq_left retry] at h_plan
            rw [← (Prod.mk.inj (Prod.mk.inj (ok_inj h_plan)).2).1]
            exact keptIss
      all_goals
        split at h_plan
        · simp only [lift, bind_ok] at h_plan
          split at h_plan
          · obtain ⟨⟨allow, row2⟩, hchk, h_plan⟩ := bind_ok_inv h_plan
            simp only [uncurry_apply_pair] at h_plan
            have h2_iss := retransmission_allowed_preserves_iss iR iM eR eM _ row2 _ now allow hchk
            split at h_plan
            · obtain ⟨_, _, h_plan⟩ := bind_ok_inv h_plan
              obtain ⟨o, _, h_plan⟩ := bind_ok_inv h_plan
              cases o with
              | none =>
                have hpr := Prod.mk.inj (ok_inj h_plan)
                have hpr2 := Prod.mk.inj hpr.2
                rw [← hpr2.1]; exact h2_iss
              | some b1 =>
                have hpr := Prod.mk.inj (ok_inj h_plan)
                have hpr2 := Prod.mk.inj hpr.2
                rw [← hpr2.1]; exact h2_iss
            · obtain ⟨_, -, h_plan⟩ := bind_ok_inv h_plan
              obtain ⟨_, -, h_plan⟩ := bind_ok_inv h_plan
              obtain ⟨ack, -, h_plan⟩ := bind_ok_inv h_plan
              cases ack with
              | none =>
                have hpr := Prod.mk.inj (ok_inj h_plan)
                have hpr2 := Prod.mk.inj hpr.2
                rw [← hpr2.1]; exact h2_iss
              | some ack =>
                obtain ⟨_, -, h_plan⟩ := bind_ok_inv h_plan
                obtain ⟨o, -, h_plan⟩ := bind_ok_inv h_plan
                cases o with
                | none =>
                  have hpr := Prod.mk.inj (ok_inj h_plan)
                  have hpr2 := Prod.mk.inj hpr.2
                  rw [← hpr2.1]; exact h2_iss
                | some b1 =>
                  have hpr := Prod.mk.inj (ok_inj h_plan)
                  have hpr2 := Prod.mk.inj hpr.2
                  rw [← hpr2.1]; exact h2_iss
          · obtain ⟨_, _, h_plan⟩ := bind_ok_inv h_plan
            obtain ⟨o, _, h_plan⟩ := bind_ok_inv h_plan
            cases o with
            | none =>
              have hpr := Prod.mk.inj (ok_inj h_plan)
              have hpr2 := Prod.mk.inj hpr.2
              rw [← hpr2.1]
            | some b1 =>
              have hpr := Prod.mk.inj (ok_inj h_plan)
              have hpr2 := Prod.mk.inj hpr.2
              rw [← hpr2.1]
        · obtain ⟨_, _, h_plan⟩ := bind_ok_inv h_plan
          obtain ⟨o, _, h_plan⟩ := bind_ok_inv h_plan
          cases o with
          | none =>
            have hpr := Prod.mk.inj (ok_inj h_plan)
            have hpr2 := Prod.mk.inj hpr.2
            rw [← hpr2.1]
          | some b1 =>
            have hpr := Prod.mk.inj (ok_inj h_plan)
            have hpr2 := Prod.mk.inj hpr.2
            rw [← hpr2.1]
    | Held =>
      obtain ⟨row2, hrow2, h_plan⟩ := bind_ok_inv h_plan
      have hpr := Prod.mk.inj (ok_inj h_plan)
      have hpr2 := Prod.mk.inj hpr.2
      rw [← hpr2.1]
      exact hold_preserves_iss iR iM eR eM { row1 with owes := false } row2 now hrow2
    | Nothing =>
      have hpr := Prod.mk.inj (ok_inj h_plan)
      have hpr2 := Prod.mk.inj hpr.2
      rw [← hpr2.1]
  have hlt_main :
      TcpProtoSpec.lt32
        (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row'.incarnation.send.iss.val) = true := by
    rw [hrow'_iss, hrow1_iss, ← hprev_last_eq]
    exact hlt_iss1
  refine ⟨hlt_main, ?_⟩
  intro a old hpos hnxt
  unfold TcpProtoSpec.ReopenIsnOk
  rw [hnxt]
  have hsub_u32 :
      UInt32.ofNat row.reopen.prev_max.val - 1 =
      UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub]
    simp only [UInt32.toNat_ofNat', UInt32.toNat_one]
    omega
  rw [hsub_u32]
  exact hlt_main

/-- SendMSS for the MSS option `mss` (the default for the network without
one, RFC 9293 section 3.7.1 MUST-15). -/
def peerSendMss (n : fictionet_proto_tcp.segment.Network) (mss : Option U16) : Nat :=
  match mss with
  | none => match n with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
  | some m => m.val

/-- This end's MSS for the network. -/
def ownMss (n : fictionet_proto_tcp.segment.Network) : Nat :=
  match n with | .V4 _ _ => conn.MSS_V4.val | .V6 _ _ => conn.MSS_V6.val

/-- RFC 9293 section 3.7.1 (`Conn::send_mss_for`): Eff.snd.MSS =
min(SendMSS + 20, MMS_S) - TCPhdrsize, with SendMSS the MSS option or the
default for the network (MUST-15), MMS_S this end's MSS plus twenty capped by
the path MSS, and the twelve octets of the Timestamps option counted when this
end offers Timestamps and the segment carries them. -/
theorem send_mss_for_val {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v) :
    v.val = min (min (peerSendMss c.incarnation.ends.network mss) (ownMss c.incarnation.ends.network))
        c.incarnation.send_cold.path_mss.val - (if connSynTimestampOffer c && b then 12 else 0) := by
  unfold arrive.Conn.send_mss_for at h
  obtain ⟨⟨n, v6⟩, hnv, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨peer, hpeer, h⟩ := bind_ok_inv h
  have hOffer : conn.Conn.syn_timestamp_offer iR iM eR eM
      { c with incarnation.ends := { c.incarnation.ends with network := n } } = ok (connSynTimestampOffer c) :=
    syn_timestamp_offer_readback iR iM eR eM _
  rw [hOffer, bind_ok] at h
  obtain ⟨opts, hopts, h⟩ := bind_ok_inv h
  obtain ⟨ours, hours, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, hsub⟩ := bind_ok_inv h
  have hcast : ∀ m : U16, (UScalar.cast .U64 m : U64).val = m.val := by
    intro m
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    have hm := m.hBounds
    simp only [UScalarTy.numBits] at hm
    exact Nat.mod_eq_of_lt (by omega)
  have hn : n = c.incarnation.ends.network := by
    cases hne : c.incarnation.ends.network <;> rw [hne] at hnv <;> exact (Prod.mk.inj (ok_inj hnv)).1.symm
  have hv6 : v6 = (match c.incarnation.ends.network with | .V4 _ _ => false | .V6 _ _ => true) := by
    cases hne : c.incarnation.ends.network <;> rw [hne] at hnv <;> exact (Prod.mk.inj (ok_inj hnv)).2.symm
  rw [hn] at hours
  have hpv : peer.val = peerSendMss c.incarnation.ends.network mss := by
    cases mss with
    | none =>
      simp only [peerSendMss]
      cases hne : c.incarnation.ends.network <;> rw [hne] at hv6 <;> subst hv6 <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpeer <;> obtain rfl := ok_inj hpeer <;> rfl
    | some m => obtain rfl := ok_inj hpeer; exact hcast m
  have hoursv : ours.val = ownMss c.incarnation.ends.network := by
    unfold arrive.Conn.receive_mss at hours
    simp only [ownMss]
    cases hne : c.incarnation.ends.network <;> simp only [hne, bind_ok, Bool.false_eq_true, ↓reduceIte] at hours <;>
      obtain rfl := ok_inj hours <;> rfl
  have hoptsv : opts.val = (if connSynTimestampOffer c && b then 12 else 0) := by
    split at hopts
    · rename_i hc; obtain rfl := ok_inj hopts; simp only [hc, ↓reduceIte]; simp [arrive.TIMESTAMPS_LEN]
    · rename_i hc; obtain rfl := ok_inj hopts; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
  have hi1v : i1.val = min peer.val ours.val := by
    clear * - hi1
    unfold seq.min64 at hi1
    split at hi1 <;> obtain rfl := ok_inj hi1 <;> scalar_tac
  have hi2v : i2.val = min i1.val c.incarnation.send_cold.path_mss.val := by
    clear * - hi2
    unfold seq.min64 at hi2
    split at hi2 <;> obtain rfl := ok_inj hi2 <;> scalar_tac
  obtain ⟨r, hr, hrv⟩ := sub0_eq i2 opts
  rw [hsub] at hr; obtain rfl := ok_inj hr
  rw [hrv, hi2v, hi1v, hpv, hoursv, hoptsv]

/-- What `Conn::agree` sets: the send MSS `send_mss_for` gives on the row it
starts from, and the Timestamps agreement (on only when this end offers them
and the segment carries them, with TS.Recent from the segment). -/
theorem agree_parts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (mss : Option U16) (window_scale : Option U8)
    (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (c' : conn.Conn B E)
    (hagree : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift = ok c') :
    arrive.Conn.send_mss_for iR iM eR eM c mss stamps.isSome = ok c'.incarnation.agreed.send_mss ∧
    (connSynTimestampOffer c = false → c'.incarnation.agreed.stamps = .Off ∧ c'.incarnation.ts_recent = c.incarnation.ts_recent) ∧
    (connSynTimestampOffer c = true →
      (stamps = none → c'.incarnation.agreed.stamps = .Off) ∧
      (∀ tv te, stamps = some (tv, te) →
        c'.incarnation.agreed.stamps = .On ∧ c'.incarnation.ts_recent = tv ∧ c'.incarnation.karn.active = false)) := by
  unfold arrive.Conn.agree at hagree
  obtain ⟨ours, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨⟨i, i1, s⟩, -, hagree⟩ := bind_ok_inv hagree
  simp only [uncurry_apply_pair] at hagree
  have hOffer : conn.Conn.syn_timestamp_offer iR iM eR eM
      { c with
        incarnation.agreed := { c.incarnation.agreed with
          receive_mss := ours
          send_shift := i
          receive_shift := i1
          scaling := s } } = ok (connSynTimestampOffer c) :=
    syn_timestamp_offer_readback iR iM eR eM _
  rw [hOffer, bind_ok] at hagree
  obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, hst_res, hagree⟩ := bind_ok_inv hagree
  simp only [uncurry_apply_pair] at hagree
  obtain ⟨b, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨s2, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨i3, hi3, hagree⟩ := bind_ok_inv hagree
  obtain ⟨b2, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨repair, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨⟨s3, b3⟩, -, hagree⟩ := bind_ok_inv hagree
  simp only [uncurry_apply_pair] at hagree
  obtain ⟨b4, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨cgn, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨cg1, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM _
  rw [hmask] at hagree
  obtain rfl := ok_inj hagree
  have hst1 : core.option.Option.is_some stamps1 = stamps.isSome := by
    split at hst_res
    · split at hst_res
      · obtain ⟨-, -, -, -, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
        rfl
      · obtain ⟨-, -, -, -, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
        rfl
    · obtain ⟨-, -, -, -, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
      rfl
  rw [hst1] at hi3
  refine ⟨?_, ?_, ?_⟩
  · unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss at hi3 ⊢
    exact hi3
  · intro hoff
    rw [hoff] at hst_res
    simp only [Bool.false_eq_true, ↓reduceIte] at hst_res
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
    exact ⟨rfl, rfl⟩
  · intro hon
    rw [hon] at hst_res
    simp only [↓reduceIte] at hst_res
    refine ⟨fun hst => ?_, fun tv te hst => ?_⟩
    · rw [hst] at hst_res
      obtain ⟨-, rfl, -, -, -⟩ := Prod.mk.inj (ok_inj hst_res)
      rfl
    · rw [hst] at hst_res
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
      exact ⟨rfl, rfl, rfl⟩

private theorem agree_timestamps_negotiation {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (mss : Option U16) (window_scale : Option U8)
    (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (c' : conn.Conn B E)
    (hagree : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift = ok c') :
    (connSynTimestampOffer c = false →
      c'.incarnation.agreed.stamps = .Off ∧ c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      c'.incarnation.agreed.send_mss.val = min (min
        (match mss with
          | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
          | some m => m.val)
        (match c.incarnation.ends.network with | .V4 _ _ => conn.MSS_V4.val | .V6 _ _ => conn.MSS_V6.val))
        c.incarnation.send_cold.path_mss.val) ∧
    (connSynTimestampOffer c = true →
      (stamps = none → c'.incarnation.agreed.stamps = .Off) ∧
      (∀ tv te, stamps = some (tv, te) →
        c'.incarnation.agreed.stamps = .On ∧ c'.incarnation.ts_recent = tv ∧ c'.incarnation.karn.active = false ∧
        c'.incarnation.agreed.send_mss.val = min (min
          (match mss with
            | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
            | some m => m.val)
          (match c.incarnation.ends.network with | .V4 _ _ => conn.MSS_V4.val | .V6 _ _ => conn.MSS_V6.val))
          c.incarnation.send_cold.path_mss.val - 12)) := by
  obtain ⟨hmss, hoffp, honp⟩ := agree_parts iR iM eR eM c mss window_scale stamps sack_permitted
    offered_shift c' hagree
  have hv := send_mss_for_val iR iM eR eM c mss stamps.isSome _ hmss
  constructor
  · intro hoff
    obtain ⟨h1, h2⟩ := hoffp hoff
    refine ⟨h1, h2, ?_⟩
    simp only [hoff, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hv
    rw [hv]; cases mss <;> rfl
  · intro hon
    obtain ⟨h1, h2⟩ := honp hon
    refine ⟨h1, fun tv te hst => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h2 tv te hst
    refine ⟨g1, g2, g3, ?_⟩
    simp only [hon, hst, Option.isSome_some, Bool.and_self, ↓reduceIte] at hv
    rw [hv]; cases mss <;> rfl

/-- Combined Tier-1 Gap 6 theorem (`challenge_ack_and_tw_reopen_rfc`):
summarizes RFC 5961 §7 per-second challenge-ACK rate limiting, RFC 6191 §2
TIME-WAIT SYN reuse acceptance, RFC 9293 §3.6.1 MAY-2 condition (2) `RST`
rollback to TIME-WAIT, and MAY-2 condition (1) `plan_row` reopen ISN guard. -/
theorem challenge_ack_and_tw_reopen_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_chal c_rst c_res row row' : conn.Conn B E)
    (seg : arrive.Seg) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (okFlags : U8)
    (h_chal : conn.Conn.owe_challenge_ack iR iM eR eM c = ok c_chal)
    (h_rst : arrive.Conn.restore_time_wait iR iM eR eM c = ok c_rst)
    (h_res : arrive.Conn.reset iR iM eR eM c = ok c_res)
    (h_unsent : user.Conn.syn_unsent iR iM eR eM row = ok true)
    (h_ftw : row.reopen.from_tw = true)
    (h_plan : plan_row iR iM eR eM row key built now = ok (okFlags, row', built')) :
    (let rollover : Bool :=
        decide (c.incarnation.challenge.count = 0#u32) ||
          decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)
      let effCount : Nat := if rollover then 0 else c.incarnation.challenge.count.val
      (effCount < c.settings.challenge_limit.val →
        c_chal.incarnation.ack_owed = true ∧ c_chal.incarnation.challenge.count.val = effCount + 1) ∧
      (c.settings.challenge_limit.val ≤ effCount →
        c_chal.incarnation.ack_owed = c.incarnation.ack_owed ∧ c_chal.incarnation.challenge.count.val = effCount)) ∧
    (arrive.Conn.can_reopen_time_wait iR iM eR eM c seg =
      ok ((match c.incarnation.state with | .TimeWait => true | _ => false) &&
          (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) &&
          decide (c.recv_buffer.len = 0#usize) &&
  decide (c.send_buffer.len = 0#usize) &&
  decide (c.early.len = 0#usize) &&
  decide (c.sacked.len = 0#usize) &&
          decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) &&
          ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).ack &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin) &&
          (let seqGt := TcpProtoSpec.lt32
              (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1)
              (UInt32.ofNat seg.seq.val)
            if c.settings.offer_timestamps then
              match seg.stamps with
              | none => seqGt
              | some (tsval, _) =>
                !(match c.incarnation.agreed.stamps with | .On => true | .Off => false) ||
                  TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat tsval.val) ||
                  (decide (tsval = c.incarnation.ts_recent) && seqGt)
            else seqGt))) ∧
    (∀ saved : conn.Incarnation, c.reopen.saved = some saved →
      c.incarnation.state = .SynReceived → c.reopen.from_tw = true →
      c_res.incarnation.state =
        (if (saved.timers.time_wait.val ≤ c.now.val ∧ saved.timers.time_wait.val < seq.FAR.val) ∨
            (c.now = seq.FAR ∧ saved.tw_at_far = true) then conn.State.Closed
          else conn.State.TimeWait) ∧
      ((if (saved.timers.time_wait.val ≤ c.now.val ∧ saved.timers.time_wait.val < seq.FAR.val) ∨
            (c.now = seq.FAR ∧ saved.tw_at_far = true) then conn.State.Closed
          else conn.State.TimeWait) = .TimeWait →
      c_res = c_rst ∧
      c_res.incarnation.state = .TimeWait ∧
      c_res.incarnation.recv.next = saved.recv.next ∧
      c_res.incarnation.send.max = saved.send.max ∧
      c_res.incarnation.ts_recent = saved.ts_recent ∧
      c_res.incarnation.agreed = saved.agreed ∧
      c_res.incarnation.timers.time_wait = saved.timers.time_wait)) ∧
    (TcpProtoSpec.lt32
      (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
      (UInt32.ofNat row'.incarnation.send.iss.val) = true ∧
      ∀ (a : TcpProtoSpec.Agreed) (old : List TcpProtoSpec.Event),
        1 ≤ row.reopen.prev_max.val →
        (TcpProtoSpec.sndState a old).nxt = UInt32.ofNat row.reopen.prev_max.val →
        TcpProtoSpec.ReopenIsnOk a old (UInt32.ofNat row'.incarnation.send.iss.val)) := by
  have hc := owe_challenge_ack_rfc iR iM eR eM c c_chal h_chal
  have hp := plan_row_reopen_isn_rfc iR iM eR eM row row' key built built' now okFlags h_unsent h_ftw h_plan
  refine ⟨⟨hc.2.1, hc.2.2.1⟩, can_reopen_time_wait_rfc iR iM eR eM c seg, ?_, hp⟩
  intro saved selected hst hft
  have hr := restore_time_wait_reset_rfc iR iM eR eM c c_rst c_res saved selected h_rst h_res
  obtain ⟨state, keep⟩ := hr.2 hst hft
  refine ⟨state, fun live => ?_⟩
  rw [keep live]
  exact ⟨rfl, hr.1.1, hr.1.2.1, hr.1.2.2.2.2.1, hr.1.2.2.2.2.2.2.2.1,
    hr.1.2.2.2.2.2.2.2.2.1, hr.1.2.2.2.2.2.2.2.2.2.1⟩

/-! ## Decision 4: TCP Timestamps toggle & negotiation (RFC 7323 §3.2)

RFC 7323 §3.2:
> A TCP may send the Timestamps option (TSopt) in an initial <SYN> segment (i.e., a
> segment containing a SYN bit and no ACK bit). Once a TSopt has been sent or received in
> a non-<RST> segment, it MUST be sent in all segments.

RFC 7323 §3.2 (passive open):
> If the receiving TCP does not wish to use Timestamps, it MUST NOT send a TSopt in its
> <SYN,ACK>.

All layer theorems quantify universally over `c : conn.Conn B` (covering both
`c.settings.offer_timestamps = false` and `c.settings.offer_timestamps = true`). This theorem directly pins
the toggle (`Conn::set_timestamps`), active `<SYN>` option emission (`Conn::options`), and
option negotiation + MSS adjustment (`Conn::agree`) for BOTH `offer_timestamps = false`
(default, matching `smoltcp` 0.14 with full 1,460 B IPv4 MSS) and `offer_timestamps = true`
(full RFC 7323 Timestamps & PAWS with 12-octet option deduction). -/

theorem timestamps_toggle_and_negotiation_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (enabled : Bool)
    (mss : Option U16) (window_scale : Option U8)
    (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (c' : conn.Conn B E)
    (hagree : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift = ok c') :
    ((c.incarnation.state = .Closed ∨ c.incarnation.state = .Listen ∨ (c.incarnation.state = .SynSent ∧ c.incarnation.send.max = c.incarnation.send.iss)) →
      conn.Conn.set_timestamps iR iM eR eM c enabled = ok { c with settings.offer_timestamps := enabled }) ∧
    (c.incarnation.agreed.stamps = .Off →
      ∃ opts, output.Conn.options iR iM eR eM c arrive.SYN false = ok opts ∧
        (connSynTimestampOffer c = false → opts.timestamps = none) ∧
        (connSynTimestampOffer c = true →
          ∃ w, conn.Conn.tx_tsval iR iM eR eM c = ok w ∧
            opts.timestamps = some { value := w, echo := 0#u32 })) ∧
    (connSynTimestampOffer c = false →
      c'.incarnation.agreed.stamps = .Off ∧ c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      c'.incarnation.agreed.send_mss.val = min (min
        (match mss with
          | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
          | some m => m.val)
        (match c.incarnation.ends.network with | .V4 _ _ => conn.MSS_V4.val | .V6 _ _ => conn.MSS_V6.val))
        c.incarnation.send_cold.path_mss.val) ∧
    (connSynTimestampOffer c = true →
      (stamps = none → c'.incarnation.agreed.stamps = .Off) ∧
      (∀ tv te, stamps = some (tv, te) →
        c'.incarnation.agreed.stamps = .On ∧ c'.incarnation.ts_recent = tv ∧ c'.incarnation.karn.active = false ∧
        c'.incarnation.agreed.send_mss.val = min (min
          (match mss with
            | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
            | some m => m.val)
          (match c.incarnation.ends.network with | .V4 _ _ => conn.MSS_V4.val | .V6 _ _ => conn.MSS_V6.val))
          c.incarnation.send_cold.path_mss.val - 12)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro idle
    rw [TcpLayerUser.set_timestamps_readback]
    have hClosed : TcpLayerUser.connSynOfferUnsettled c = false := by
      rcases idle with h | h | ⟨h, hm⟩
      · simp [TcpLayerUser.connSynOfferUnsettled, conn.Conn.state, h]
      · simp [TcpLayerUser.connSynOfferUnsettled, conn.Conn.state, h]
      · simp [TcpLayerUser.connSynOfferUnsettled, conn.Conn.state, conn.Conn.send, h, hm]
    simp only [hClosed, Bool.false_eq_true, ↓reduceIte]
  · intro hoff
    cases hsnap : c.incarnation.send_cold.active_ts_offer <;> cases offer : c.settings.offer_timestamps <;>
      cases hsc : c.incarnation.agreed.scaling <;> cases hsk : c.incarnation.agreed.sack
    all_goals
      unfold output.Conn.options fictionet_proto_tcp.segment.Summary.absent conn.Conn.tx_tsval
        conn.Conn.syn_timestamp_offer connSynTimestampOffer
      simp only [hoff, hsnap, offer, hsc, hsk, arrive.SYN, arrive.ACK, seq.wire, lift, bind_ok,
        uncurry_apply_pair,
        show (2#u8 &&& 2#u8 != 0#u8) = true from by decide,
        show (2#u8 &&& 16#u8 = 0#u8) = true from by decide,
        decide_true, Bool.false_or, Bool.true_or, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte]
      first
        | exact ⟨_, rfl, fun _ => rfl, fun h => False.elim h⟩
        | exact ⟨_, rfl, fun h => Bool.noConfusion h, fun _ => ⟨_, rfl, rfl⟩⟩
  · exact agree_timestamps_negotiation iR iM eR eM c mss window_scale stamps sack_permitted offered_shift c' hagree

/-- The full-ring guard checks the negotiated MSS and the selected row's SYN
admission, for a row outside SYN-SENT. -/
theorem opening_syn_would_owe_reset_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg) (mss : Option U16)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row tcp.rows at_ = ok (some row))
    (notSynSent : row.incarnation.state ≠ .SynSent) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ seg mss =
      ok ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome))) &&
        (match row.incarnation.state with
          | .Listen => true
          | .TimeWait => timeWaitSynScope row seg && timeWaitSynFresh row seg
          | _ => false)) := by
  unfold Tcp.listen_syn_would_owe_reset
  simp only [has_syn, bind_ok]
  cases syn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    rw [has_rst, bind_ok]
    cases rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, selected, bind_ok]
      cases state : row.incarnation.state
      case SynSent => exact absurd state notSynSent
      case TimeWait =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        cases mss with
        | none => simp [Option.any]
        | some m =>
          have widened : (core.convert.num.FromU64U16.from m).val = m.val := by
            change (BitVec.setWidth 64 m.bv).toNat = m.val
            rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have small : core.convert.num.FromU64U16.from m ≤ arrive.TIMESTAMPS_LEN ↔ m.val ≤ 12 := by
            simp [UScalar.le_equiv, widened, arrive.TIMESTAMPS_LEN]
          have allowance : m.val + 20 ≤
              TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome) ↔
              m = 0#u16 ∨ (m.val ≤ 12 ∧ row.settings.offer_timestamps = true ∧ seg.stamps.isSome = true) := by
            have zero : m.val = 0 ↔ m = 0#u16 :=
              ⟨fun eq => UScalar.eq_of_val_eq eq, fun eq => congrArg UScalar.val eq⟩
            cases row.settings.offer_timestamps <;> cases seg.stamps <;>
              simp [TcpProtoSpec.synHdrSize, ← zero]
            all_goals omega
          simp only [lift, bind_ok, small, Option.any, allowance]
          by_cases zero : m = 0#u16
          · simp only [zero, ↓reduceIte, bind_ok, uncurry_apply_pair, true_or, decide_true, Bool.true_and]
            rw [← state]; exact can_reopen_time_wait_rfc _ _ _ _ row seg
          · simp only [zero, ↓reduceIte, false_or]
            by_cases fits : m.val ≤ 12
            · simp only [fits, ↓reduceIte, true_and]
              cases row.settings.offer_timestamps <;> cases seg.stamps <;>
                simp [bind_ok, uncurry_apply_pair]
              all_goals rw [← state]; exact can_reopen_time_wait_rfc _ _ _ _ row seg
            · simp [fits, bind_ok, uncurry_apply_pair]
      all_goals
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        cases mss with
        | none => simp [Option.any]
        | some m =>
          have widened : (core.convert.num.FromU64U16.from m).val = m.val := by
            change (BitVec.setWidth 64 m.bv).toNat = m.val
            rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have small : core.convert.num.FromU64U16.from m ≤ arrive.TIMESTAMPS_LEN ↔ m.val ≤ 12 := by
            simp [UScalar.le_equiv, widened, arrive.TIMESTAMPS_LEN]
          have allowance : m.val + 20 ≤
              TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome) ↔
              m = 0#u16 ∨ (m.val ≤ 12 ∧ row.settings.offer_timestamps = true ∧ seg.stamps.isSome = true) := by
            have zero : m.val = 0 ↔ m = 0#u16 :=
              ⟨fun eq => UScalar.eq_of_val_eq eq, fun eq => congrArg UScalar.val eq⟩
            cases row.settings.offer_timestamps <;> cases seg.stamps <;>
              simp [TcpProtoSpec.synHdrSize, ← zero]
            all_goals omega
          simp only [lift, bind_ok, small, Option.any, allowance]
          by_cases zero : m = 0#u16
          · simp only [zero, ↓reduceIte, bind_ok, uncurry_apply_pair, true_or, decide_true, Bool.true_and]
          · simp only [zero, ↓reduceIte, false_or]
            by_cases fits : m.val ≤ 12
            · simp only [fits, ↓reduceIte, true_and]
              cases row.settings.offer_timestamps <;> cases seg.stamps <;>
                simp [bind_ok, uncurry_apply_pair]
            · simp [fits, bind_ok, uncurry_apply_pair]

/-- In SYN-SENT the full-ring guard is the effective send MSS decision
`arrive_syn_sent` makes: a SYN without RST owes a reset exactly when it
leaves an effective send MSS of 0. -/
theorem syn_sent_syn_would_owe_reset_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg) (mss : Option U16)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row tcp.rows at_ = ok (some row))
    (synSent : row.incarnation.state = .SynSent) (effective : U64)
    (sendMss : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row mss seg.stamps.isSome = ok effective) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ seg mss =
      ok ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst && decide (effective = 0#u64)) := by
  unfold Tcp.listen_syn_would_owe_reset
  simp only [has_syn, bind_ok]
  cases syn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    rw [has_rst, bind_ok]
    cases rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, selected, bind_ok]
      have eta : ({ row with incarnation := { row.incarnation with state := .SynSent } } :
          conn.Conn Bf Rn) = row := by rw [← synSent]
      simp only [synSent, bind_ok, uncurry_apply_pair, ↓reduceIte, eta, core.option.Option.is_some, sendMss]

/-- The listener's full-ring guard reads the explicit MSS and the
timestamp overhead the incoming SYN would negotiate. -/
theorem listen_syn_would_owe_reset_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg) (mss : Option U16)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row tcp.rows at_ = ok (some row))
    (listening : row.incarnation.state = .Listen) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ seg mss =
      ok ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome)))) := by
  simpa only [listening, Bool.and_true] using
    opening_syn_would_owe_reset_spec mem tcp at_ row seg mss selected (by rw [listening]; intro h; cases h)

/-- Compare the exact first MSS and timestamp options from the decoded SYN
with the timestamp offer read for its listener. -/
theorem listen_syn_would_owe_reset_decoded {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (d : fictionet_proto_tcp.segment.Decoded) (wire : TcpProtoSpec.Segment)
    (sg : arrive.Seg) (offer : Bool)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row tcp.rows at_ = ok (some row))
    (listening : row.incarnation.state = .Listen) (offerRead : row.settings.offer_timestamps = offer)
    (stamps : sg.stamps = d.options.timestamps.map (fun t => (t.value, t.echo)))
    (hrep : TcpSegmentRfc.Rep d.options wire.options)
    (hflags : wire.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ sg d.options.mss =
      ok (wire.header.flags.syn && !wire.header.flags.rst &&
        wire.mssValues.head?.any (fun m => decide
          (m + 20 ≤ TcpProtoSpec.synHdrSize (TcpProtoSpec.tsUsedWith offer wire)))) := by
  have stampPresent := congrArg Option.isSome hrep.ts
  simp only [Option.isSome_map] at stampPresent
  have carries : sg.stamps.isSome = !wire.tsValues.isEmpty := by
    rw [stamps, Option.isSome_map]
    change d.options.timestamps.isSome = wire.tsValues.head?.isSome at stampPresent
    rw [stampPresent]
    cases wire.tsValues <;> rfl
  have firstMss : d.options.mss.map (fun m => m.val) = wire.mssValues.head? := hrep.mss
  rw [listen_syn_would_owe_reset_spec mem tcp at_ row sg d.options.mss selected listening,
    ← hflags, offerRead, carries, ← firstMss]
  unfold TcpProtoSpec.tsUsedWith
  cases d.options.mss <;> rfl

/-- With a full reply ring, a reset owed by either guard leaves this offer
untaken after the selected row's timer step. -/
theorem take_general_reset_queue_full {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp start stepped : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now effective : U64) (slot : Usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ring : Slice Owed)
    (clock : Tcp.step_clock mem tcp now = ok (effective, start))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (segment : arrive.seg_of d (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem start net d.fields.source_port d.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem start slot effective = ok (false, stepped))
    (readRing : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref stepped.owed = ok ring)
    (full : stepped.owed_len = Slice.len ring)
    (legacy : Bool) (readLegacy : Tcp.row_would_owe_reset mem stepped slot sg = ok legacy)
    (cold : legacy = false → Tcp.listen_syn_would_owe_reset mem stepped slot sg d.options.mss = ok true) :
    Tcp.take_general mem tcp net bytes sy ce now = ok (.Untaken, stepped) := by
  unfold Tcp.take_general
  rw [clock, bind_ok]
  simp only [uncurry_apply_pair]
  rw [decode, bind_ok]
  dsimp only
  rw [segment, bind_ok, admitted, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases stamp : sg.stamps
  case' some p => cases p
  all_goals
    simp only [bind_ok, uncurry_apply_pair, find, tick, Bool.false_eq_true, ↓reduceIte]
    rw [readRing, bind_ok]
    have same (actual : Option (U32 × U32)) (read : sg.stamps = actual) :
        ({ sg with stamps := actual } : arrive.Seg) = sg := by rw [← read]
    simp only [full, ↓reduceIte, same _ stamp, readLegacy, bind_ok]
    cases legacy with
    | false => simp [cold rfl]
    | true => rfl


/-- A finite wake or an exact TIME-WAIT deadline can trigger a tick in offer. -/
def offerWakeActive {B E : Type} (row : conn.Conn B E) : Bool :=
  decide (row.incarnation.timers.wake < seq.FAR) ||
    (row.incarnation.tw_at_far &&
      (match row.incarnation.state with | .TimeWait => true | _ => false))

theorem offer_time_wait_read (state : conn.State) :
    conn.State.Insts.CoreCmpPartialEqState.eq state .TimeWait =
      ok (match state with | .TimeWait => true | _ => false) := by
  cases state <;> simp [conn.State.Insts.CoreCmpPartialEqState.eq, conn.State.read_discriminant]

theorem offer_wake_active_read {B E : Type} (row : conn.Conn B E) :
    (decide (row.incarnation.timers.wake < seq.FAR) ||
      (row.incarnation.tw_at_far &&
        (match row.incarnation.state with | .TimeWait => true | _ => false))) =
      offerWakeActive row := rfl

theorem offerWakeActive_of_finite {B E : Type} {row : conn.Conn B E}
    (finite : row.incarnation.timers.wake < seq.FAR) : offerWakeActive row = true := by
  simp [offerWakeActive, finite]

theorem offerWakeActive_iff {B E : Type} {row : conn.Conn B E} :
    offerWakeActive row = true ↔ row.incarnation.timers.wake < seq.FAR ∨
      (row.incarnation.state = .TimeWait ∧ row.incarnation.tw_at_far = true) := by
  cases state : row.incarnation.state <;> simp [offerWakeActive, state]

#print axioms timeWaitSynFresh_eq_honor
#print axioms opening_syn_would_owe_reset_spec
#print axioms syn_sent_syn_would_owe_reset_spec
#print axioms listen_syn_would_owe_reset_spec
#print axioms listen_syn_would_owe_reset_decoded
#print axioms take_general_reset_queue_full

end TcpLayerTier1
