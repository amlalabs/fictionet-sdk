import TcpLayerTopHandshakeConnOps
import TcpLayerDispatch
import RttProofs

/-! # Phase 1 per-function `*_spec` lemmas for `SYN-SENT` arrival and `reset`

Invariant-independent Aeneas `*_spec` lemmas (named projections only) for:
* `sample_spec`, `sample_karn_spec`, `sample_from_ack_spec`
* `rto_ms_spec`, `set_retransmit_spec`, `syn_acked_spec`
* `note_urgent_spec`
* `close_row_spec`, `reset_non_syn_recv_spec`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeConnOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentSpecs

private theorem bind_eq_ok {α β : Type} {x : Result α} {k : α → Result β} {v : α}
    (h : x = ok v) : (do let a ← x; k a) = k v := by
  rw [h, bind_ok]

private theorem agreed_with_stamps (a : conn.Agreed) : { a with stamps := a.stamps } = a := rfl

private theorem sample_repr (s : fictionet_core.rtt.TcpSample) :
    RttSpec.Tcp.Sample.Representable (RttProofs.sample s) := by
  simp only [RttSpec.Tcp.Sample.Representable, RttProofs.sample, RttSpec.clockLimit]
  constructor <;> scalar_tac

private theorem cold_mask_val_and_eq {m1 m2 : U8}
    (h : (m1 &&& conn.COLD_DEFERRED) = (m2 &&& conn.COLD_DEFERRED)) :
    (m1.val &&& conn.COLD_DEFERRED.val) = (m2.val &&& conn.COLD_DEFERRED.val) := by
  have hv := congrArg UScalar.val h
  simpa [UScalar.val_and] using hv

private theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

/-! ## RTT sampling helpers (`sample`, `sample_karn`, `sample_from_ack`) -/

theorem sample_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (echo : U32)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ rtt' : fictionet_core.rtt.Tcp,
      arrive.Conn.sample bR bM eR eM c echo = ok { c with rtt := rtt' } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample
  simp only [lift, bind_ok]
  split
  · exact ⟨c.rtt, rfl, hbnd⟩
  · obtain ⟨t, ht, htv⟩ := ok_of_spec (RttProofs.tcp_observe_spec c.rtt_config c.rtt _ hvalid hbnd)
    rw [ht, bind_ok]
    refine ⟨t, rfl, ?_⟩
    rw [htv]
    exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩
      (RttProofs.tcp c.rtt) _ hbnd (sample_repr _)

theorem sample_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ rtt' : fictionet_core.rtt.Tcp,
      arrive.Conn.sample_karn bR bM eR eM c =
        ok { c with rtt := rtt', karn := { c.karn with active := false } } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_karn
  split
  · exact ⟨c.rtt, rfl, hbnd⟩
  · obtain ⟨t, ht, htv⟩ := ok_of_spec (RttProofs.tcp_observe_spec c.rtt_config c.rtt _ hvalid hbnd)
    rw [ht, bind_ok]
    refine ⟨t, rfl, ?_⟩
    rw [htv]
    exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩
      (RttProofs.tcp c.rtt) _ hbnd (sample_repr _)

theorem sample_from_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (karn' : conn.KarnRtt),
      arrive.Conn.sample_from_ack bR bM eR eM c stamps ack =
        ok { c with rtt := rtt', karn := karn' } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_from_ack
  cases hst : c.agreed.stamps with
  | On =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    have hag : { c.agreed with stamps := conn.Stamps.On } = c.agreed := by rw [← hst]
    cases stamps with
    | none =>
      refine ⟨c.rtt, { c.karn with active := false }, ?_, hbnd⟩
      simp [hag]
    | some p =>
      rcases p with ⟨fst, echo⟩
      obtain ⟨rtt', hrtt, hrb⟩ := sample_spec bR bM eR eM
        { c with agreed := { c.agreed with stamps := .On }, karn := { c.karn with active := false } }
        echo hvalid hbnd
      refine ⟨rtt', { c.karn with active := false }, ?_, hrb⟩
      change arrive.Conn.sample bR bM eR eM
        { c with agreed := { c.agreed with stamps := .On }, karn := { c.karn with active := false } }
        echo = ok { c with rtt := rtt', karn := { c.karn with active := false } }
      rw [hrtt]
      simp [hag]
  | Off =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hag : { c.agreed with stamps := conn.Stamps.Off } = c.agreed := by rw [← hst]
    by_cases hk : (c.karn.active && (ack >= c.karn.seq)) = true
    · simp only [hk, ↓reduceIte]
      obtain ⟨rtt', hrtt, hrb⟩ := sample_karn_spec bR bM eR eM
        { c with agreed := { c.agreed with stamps := .Off } } hvalid hbnd
      dsimp only at hrtt
      rw [hrtt]
      exact ⟨rtt', { c.karn with active := false }, by simp [hag], hrb⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨c.rtt, c.karn, by simp [hag], hbnd⟩

/-! ## `rto_ms`, `set_retransmit`, and `syn_acked` -/

theorem rto_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ rto : U64,
      conn.Conn.rto_ms bR bM eR eM c = ok rto ∧
      rto.val = min (RttProofs.tcp c.rtt).rto seq.FAR.val := by
  unfold conn.Conn.rto_ms
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (RttProofs.tcp_rto_spec c.rtt)
  rw [hr, bind_ok]
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]
    have : seq.FAR.val < 2 ^ UScalarTy.U128.numBits := by scalar_tac
    exact Nat.mod_eq_of_lt this
  by_cases hgt : r > UScalar.cast .U128 seq.FAR
  · simp only [hgt, ↓reduceIte]
    refine ⟨seq.FAR, rfl, ?_⟩
    have : r.val > seq.FAR.val := by
      have : r.val > (UScalar.cast .U128 seq.FAR).val := by scalar_tac
      omega
    omega
  · simp only [hgt, ↓reduceIte]
    refine ⟨UScalar.cast .U64 r, rfl, ?_⟩
    have hle : r.val ≤ seq.FAR.val := by
      have : r.val ≤ (UScalar.cast .U128 seq.FAR).val := by scalar_tac
      omega
    have hlt64 : r.val < 2 ^ UScalarTy.U64.numBits := by
      have : seq.FAR.val < 2 ^ UScalarTy.U64.numBits := by scalar_tac
      omega
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt64]
    omega

theorem set_retransmit_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at' : U64) :
    ∃ w : U64,
      conn.Conn.set_retransmit bR bM eR eM c at' =
        ok { c with timers := { c.timers with retransmit := at', wake := w } } ∧
      w.val =
        min at'.val (min c.timers.persist.val
          (min c.timers.time_wait.val (min c.timers.ack.val c.timers.idle.val))) := by
  unfold conn.Conn.set_retransmit
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.timers with retransmit := at' }
  rw [hw, bind_ok]
  exact ⟨w, rfl, hwv⟩

theorem syn_acked_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.syn_acked bR bM eR eM c seg = ok c' ∧
      c'.state = c.state ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      c'.reopen = c.reopen ∧
      c'.send = c.send ∧
      c'.recv = c.recv ∧
      c'.agreed = c.agreed ∧
      c'.congestion = c.congestion ∧
      c'.rtt_config = c.rtt_config ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      c'.sacked = c.sacked ∧
      c'.isn = c.isn ∧
      c'.reset = c.reset ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.ack_owed = c.ack_owed ∧
      c'.cold_mask = c.cold_mask ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.reports = c.reports ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.ack = c.timers.ack ∧
      (c.send.una.val ≥ c.send.max.val → c'.timers.retransmit = seq.FAR) ∧
      (c.send.una.val < c.send.max.val →
        c'.timers.retransmit.val = min (c.now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max) ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) := by
  unfold arrive.Conn.syn_acked
  obtain ⟨rtt1, karn1, hs1, hrb1⟩ := sample_from_ack_spec bR bM eR eM c seg.stamps c.send.una hvalid hbnd
  rw [hs1, bind_ok]
  obtain ⟨rtt2, hbd, hbdv⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec rtt1)
  rw [hbd, bind_ok]
  have hrb2 : (RttProofs.tcp rtt2).Bounded := by
    rw [hbdv]
    exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp rtt1) hrb1
  have hstep2 : ∃ c2 : conn.Conn B E,
      (if c.send.una >= c.send.max then
        conn.Conn.set_retransmit bR bM eR eM
          { c with rtt := rtt2, karn := karn1, retrans := { c.retrans with r1_advised := false } } seq.FAR
      else do
        let i ← conn.Conn.rto_ms bR bM eR eM
          { c with rtt := rtt2, karn := karn1, retrans := { c.retrans with una_since := c.now, r1_advised := false } }
        let at' ← lift (core.num.U64.saturating_add c.now i)
        conn.Conn.set_retransmit bR bM eR eM
          { c with rtt := rtt2, karn := karn1, retrans := { c.retrans with una_since := c.now, r1_advised := false } } at')
      = ok c2 ∧
      c2.state = c.state ∧ c2.generation = c.generation ∧ c2.ends = c.ends ∧ c2.bound = c.bound ∧
      c2.opened = c.opened ∧ c2.reopen = c.reopen ∧ c2.send = c.send ∧ c2.recv = c.recv ∧
      c2.agreed = c.agreed ∧ c2.congestion = c.congestion ∧ c2.rtt_config = c.rtt_config ∧
      c2.rtt = rtt2 ∧ c2.sacked = c.sacked ∧ c2.isn = c.isn ∧ c2.reset = c.reset ∧
      c2.now = c.now ∧ c2.owes = c.owes ∧ c2.ack_owed = c.ack_owed ∧ c2.cold_mask = c.cold_mask ∧
      c2.tx_base_sum = c.tx_base_sum ∧ c2.tx_max_len = c.tx_max_len ∧ c2.reports = c.reports ∧
      c2.timers.persist = c.timers.persist ∧ c2.timers.time_wait = c.timers.time_wait ∧
      c2.timers.ack = c.timers.ack ∧
      (c.send.una.val ≥ c.send.max.val → c2.timers.retransmit = seq.FAR) ∧
      (c.send.una.val < c.send.max.val →
        c2.timers.retransmit.val = min (c.now.val + min (RttProofs.tcp rtt2).rto seq.FAR.val) U64.max) ∧
      c2.timers.wake.val =
        min c2.timers.retransmit.val (min c2.timers.persist.val
          (min c2.timers.time_wait.val (min c2.timers.ack.val c2.timers.idle.val))) := by
    by_cases hge : c.send.una >= c.send.max
    · simp only [hge, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := set_retransmit_spec bR bM eR eM
        { c with rtt := rtt2, karn := karn1, retrans := { c.retrans with r1_advised := false } } seq.FAR
      rw [hw]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        fun hlt => by scalar_tac, hwv⟩
    · simp only [hge, ↓reduceIte]
      obtain ⟨rto, hrto, hrtov⟩ := rto_ms_spec bR bM eR eM
        { c with rtt := rtt2, karn := karn1, retrans := { c.retrans with una_since := c.now, r1_advised := false } }
      rw [hrto, bind_ok]
      simp only [lift, bind_ok]
      let at' := core.num.U64.saturating_add c.now rto
      have hatv : at'.val = min (c.now.val + rto.val) U64.max := sat_add_val c.now rto
      obtain ⟨w, hw, hwv⟩ := set_retransmit_spec bR bM eR eM
        { c with rtt := rtt2, karn := karn1, retrans := { c.retrans with una_since := c.now, r1_advised := false } } at'
      rw [hw]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => by scalar_tac, fun _ => by rw [hatv, hrtov], hwv⟩
  obtain ⟨c2, hc2, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
    h2_rc, h2_rtt, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm, h2_txb, h2_txm,
    h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge, h2_rlt, h2_tw⟩ := hstep2
  rw [hc2, bind_ok]
  unfold alive.Conn.idle_on
  cases c2.idle with
  | Off =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c2, rfl, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
      h2_rc, by rw [h2_rtt]; exact hrb2, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm,
      h2_txb, h2_txm, h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge, by rw [h2_rtt]; exact h2_rlt, h2_tw⟩
  | On =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨ka, ut, idle1, w, harm, -, htw, -, -, -⟩ := arm_idle_spec bR bM eR eM c2
    rw [harm]
    refine ⟨_, rfl, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
      h2_rc, by rw [h2_rtt]; exact hrb2, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm,
      h2_txb, h2_txm, h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge,
      fun h => by rw [h2_rtt]; exact h2_rlt h, htw⟩

/-! ## `note_urgent` and `close_row` / `reset` -/

theorem note_urgent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hbuf : c.recv.buffer.len.val + 1 ≤ U64.max)
    (hbase_hi : base.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c'.state = c.state ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      c'.reopen = c.reopen ∧
      c'.send = c.send ∧
      c'.recv.irs = c.recv.irs ∧
      c'.recv.next = c.recv.next ∧
      c'.recv.edge = c.recv.edge ∧
      c'.recv.buffer = c.recv.buffer ∧
      c'.recv.early = c.recv.early ∧
      c'.recv.fin = c.recv.fin ∧
      c'.agreed = c.agreed ∧
      c'.congestion = c.congestion ∧
      c'.rtt = c.rtt ∧
      c'.rtt_config = c.rtt_config ∧
      c'.sacked = c.sacked ∧
      c'.isn = c.isn ∧
      c'.reset = c.reset ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.ack_owed = c.ack_owed ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.timers = c.timers ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold arrive.Conn.note_urgent
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U64 c.recv.buffer.len).val = c.recv.buffer.len.val := by
    rw [UScalar.cast_val_eq]
    have hlt : c.recv.buffer.len.val < 2 ^ UScalarTy.U64.numBits := by scalar_tac
    exact Nat.mod_eq_of_lt hlt
  have hb1 : (UScalar.cast_fromBool .U64 c.recv.fin).val ≤ 1 := by
    cases c.recv.fin <;> decide
  obtain ⟨held, hheld, -⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv.buffer.len)
      (y := UScalar.cast_fromBool .U64 c.recv.fin) (by scalar_tac))
  rw [hheld, bind_ok]
  unfold seq.sub0
  simp only [bind_ok]
  obtain ⟨up, hup, -⟩ := ok_of_spec
    (lift_seq_spec base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) hbase_hi)
  rw [hup, bind_ok]
  let i2 := core.num.U64.saturating_sub c.recv.next held
  let i5 : U64 := if up > c.recv.urgent then up else c.recv.urgent
  have hi5 : (if up > c.recv.urgent then ok up else ok c.recv.urgent) = ok i5 := by
    dsimp only [i5]; split <;> rfl
  have hi5_ge : up.val ≤ i5.val := by
    dsimp only [i5]; split <;> scalar_tac
  rw [hi5, bind_ok]
  by_cases hgt : up > core.num.U64.saturating_sub c.recv.next held
  · simp only [hgt, ↓reduceIte]
    by_cases hsig : ((¬ c.recv_cold.urgent_signaled) || (up > c.recv.urgent)) = true
    · simp only [hsig, ↓reduceIte]
      have hge : i2.val ≤ i5.val := by
        have : i2.val < up.val := by scalar_tac
        omega
      obtain ⟨i6, hi6, -⟩ := ok_of_spec (UScalar.sub_spec (x := i5) (y := i2) hge)
      rw [hi6, bind_ok]
      obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
      rw [hm]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cold_mask_val_and_eq hcd⟩
    · simp only [hsig, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem close_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ m : U8,
      arrive.Conn.close_row bR bM eR eM c =
        ok { c with
             state := .Closed,
             owes := match c.reset with | .None => false | .Owed _ _ _ _ => true,
             ack_owed := false, changed := true,
             keep_alive_owed := conn.KeepAlive.No,
             cold_mask := m, timers := conn.Timers.NONE,
             send := { c.send with fin := .None },
             keep_alive_at := seq.FAR,
             user_timeout_at := seq.FAR,
             reopen := { c.reopen with tw_at_far := false } } ∧
      (m.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold arrive.Conn.close_row
  refine ⟨c.cold_mask &&& ~~~conn.COLD_DEFERRED, ?_, ?_⟩
  · cases h : c.reset <;> simp [h, lift, bind_ok]
  · have h1 : (c.cold_mask &&& ~~~conn.COLD_DEFERRED).val =
        (c.cold_mask.bv &&& ~~~conn.COLD_DEFERRED.bv).toNat := rfl
    have h2 : conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.bv.toNat := rfl
    rw [h1, h2, ← BitVec.toNat_and, BitVec.and_assoc]
    have hzero : (~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv) = 0#8 := by
      ext i; simp
    rw [hzero, BitVec.and_zero]
    rfl

theorem reset_non_syn_recv_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hns : c.state ≠ .SynReceived) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.reset bR bM eR eM c = ok c' ∧
      c'.state = .Closed ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.now = c.now ∧
      c'.owes = (match c.reset with | .None => false | .Owed _ _ _ _ => true) ∧
      c'.ack_owed = false ∧
      c'.reset = c.reset ∧
      c'.reports.pending = true ∧
      c'.reports.close = .Aborted ∧
      c'.timers = conn.Timers.NONE ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.send.fin = .None ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold arrive.Conn.reset
  rw [bind_eq_ok (v := (c.state, false)) (by cases h : c.state <;> simp_all)]
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [bind_eq_ok (v := false) (by cases h : c.state <;> simp_all)]
  rw [bind_eq_ok (v := (c.opened, match c.opened with | .Active => false | .Passive => true))
    (by cases c.opened <;> rfl)]
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨m, hcr, hcd⟩ := close_row_spec bR bM eR eM
    { c with reports := { c.reports with close := .Aborted, pending := true } }
  rw [hcr, bind_ok]
  unfold ring.Ring.clear assemble.Runs.clear
  simp only [bind_ok]
  obtain ⟨m2, hm2, hcd2⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm2, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, (cold_mask_val_and_eq hcd2).trans hcd⟩

theorem listen_again_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ m : U8,
      arrive.Conn.listen_again bR bM eR eM c =
        ok { c with
             state := .Listen, ack_owed := false,
             keep_alive_owed := conn.KeepAlive.No,
             cold_mask := m, timers := conn.Timers.NONE,
             send := { c.send with
               buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
               fin := .None },
             recv := { c.recv with
               buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
               fin := false,
               early := { c.recv.early with len := 0#usize } },
             keep_alive_at := seq.FAR,
             user_timeout_at := seq.FAR } ∧
      (m.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear
  simp only [lift, bind_ok]
  refine ⟨c.cold_mask &&& ~~~conn.COLD_DEFERRED, rfl, ?_⟩
  have h1 : (c.cold_mask &&& ~~~conn.COLD_DEFERRED).val =
      (c.cold_mask.bv &&& ~~~conn.COLD_DEFERRED.bv).toNat := rfl
  have h2 : conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.bv.toNat := rfl
  rw [h1, h2, ← BitVec.toNat_and, BitVec.and_assoc]
  have hzero : (~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv) = 0#8 := by
    ext i; simp
  rw [hzero, BitVec.and_zero]
  rfl

/-! ## `arrive_syn_sent_spec` and `row_would_owe_reset_spec` -/

private theorem has_ok (flags bit : U8) :
    ∃ b : Bool, arrive.has flags bit = ok b ∧
      (b = true ↔ (flags &&& bit) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& bit) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [bne_iff_ne, ne_eq]
  · simp only [bne_eq_false_iff_eq]

private theorem segment_length_ok (sg : arrive.Seg) (ht : sg.text.val < 4294967296) :
    ∃ L : U64, arrive.segment_length sg = ok L ∧ L.val ≤ sg.text.val + 2 := by
  unfold arrive.segment_length
  obtain ⟨bs, hbs, -, -⟩ := has_ok sg.flags arrive.SYN
  obtain ⟨bf, hbf, -, -⟩ := has_ok sg.flags arrive.FIN
  rw [hbs, bind_ok]
  let syn : U64 := if bs then 1#u64 else 0#u64
  have hsyn : (if bs then ok 1#u64 else ok 0#u64) = ok syn := by dsimp only [syn]; cases bs <;> rfl
  have hsyn_le : syn.val ≤ 1 := by dsimp only [syn]; cases bs <;> decide
  rw [hsyn, bind_ok, hbf, bind_ok]
  let fin : U64 := if bf then 1#u64 else 0#u64
  have hfin : (if bf then ok 1#u64 else ok 0#u64) = ok fin := by dsimp only [fin]; cases bf <;> rfl
  have hfin_le : fin.val ≤ 1 := by dsimp only [fin]; cases bf <;> decide
  rw [hfin, bind_ok]
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U64 sg.text).val = sg.text.val := by
    rw [UScalar.cast_val_eq]
    have hlt : sg.text.val < 2 ^ UScalarTy.U64.numBits := by
      have : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
      omega
    exact Nat.mod_eq_of_lt hlt
  have hmax : UScalar.max .U64 = 18446744073709551615 := by scalar_tac
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 sg.text) (y := syn) (by omega))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := fin) (by omega))
  rw [hi2]
  exact ⟨i2, rfl, by omega⟩

private theorem reset_for_ok (sg : arrive.Seg) (ht : sg.text.val < 4294967296) :
    ∃ rep : arrive.Reply, arrive.reset_for sg = ok rep ∧
      ((sg.flags &&& arrive.RST) ≠ 0#u8 → rep = .None) ∧
      ((sg.flags &&& arrive.RST) = 0#u8 → (sg.flags &&& arrive.ACK) ≠ 0#u8 → rep = .Reset sg.ack) := by
  unfold arrive.reset_for
  obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok sg.flags arrive.RST
  rw [hbr, bind_ok]
  cases br with
  | true =>
    simp only [↓reduceIte]
    exact ⟨.None, rfl, fun _ => rfl, fun h0 _ => False.elim ((hbr_t.mp rfl) h0)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hr0 : (sg.flags &&& arrive.RST) = 0#u8 := hbr_f.mp rfl
    obtain ⟨ba, hba, -, hba_f⟩ := has_ok sg.flags arrive.ACK
    rw [hba, bind_ok]
    cases ba with
    | true =>
      simp only [↓reduceIte]
      exact ⟨.Reset sg.ack, rfl, fun h => False.elim (h hr0), fun _ _ => rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      have ha0 : (sg.flags &&& arrive.ACK) = 0#u8 := hba_f.mp rfl
      obtain ⟨L, hL, hLv⟩ := segment_length_ok sg ht
      rw [hL, bind_ok]
      have hcast : (UScalar.cast UScalarTy.U64 sg.seq).val = sg.seq.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simp at this; omega)
      have hmax : UScalar.max .U64 = 18446744073709551615 := by scalar_tac
      have hadd_le : (UScalar.cast UScalarTy.U64 sg.seq).val + L.val ≤ UScalar.max .U64 := by
        have hs := sg.seq.hBounds; simp at hs; omega
      obtain ⟨sum, hsum, -⟩ := ok_of_spec (UScalar.add_spec hadd_le)
      rw [hsum, bind_ok]
      unfold seq.wire
      simp only [lift, bind_ok]
      exact ⟨.ResetAck (UScalar.cast .U32 (sum &&& 4294967295#u64)), rfl,
        fun h => False.elim (h hr0), fun _ h => False.elim (h ha0)⟩

private theorem arrive_syn_sent_setup {B E α : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (hshift : shift.val ≤ 14)
    (hrx : Bool) (lrx : U16) (ecnCond : Bool → Bool → Bool)
    (k : conn.Conn B E → U64 → Result α) :
    ∃ (self2 : conn.Conn B E) (i4 : U64),
      (do
        let i ← lift (core.convert.num.FromU64U32.from seg.seq)
        let i1 ← seq.CYCLE + i
        let i2 ← i1 + 1#u64
        let self1 ← arrive.Conn.agree bR bM eR eM
          { c with
            owes := true, has_rx_ack_window := hrx, last_rx_ack_window := lrx,
            last_ack_sent := i2,
            recv := { c.recv with next := i2, irs := i1, urgent := i2 },
            recv_cold := { c.recv_cold with consumed := i2 } }
          mss ws seg.stamps sack_perm shift
        let (e, ecn_enabled) ← match self1.ecn.enabled with
          | conn.Ecn.Off => ok (conn.Ecn.Off, false)
          | conn.Ecn.On => ok (conn.Ecn.On, true)
        let b3 ← arrive.has seg.flags arrive.ECE
        let b4 ← arrive.has seg.flags arrive.CWR
        let a ← if ecn_enabled && ecnCond b3 b4
          then ok { self1.agreed with ecn := conn.Ecn.On }
          else ok self1.agreed
        let self2 ← conn.Conn.refresh_cold_mask bR bM eR eM
          { self1 with agreed := a, ecn := { self1.ecn with enabled := e } }
        let i3 ← lift (core.convert.num.FromU64U16.from seg.window)
        let i4 ← i3 <<< self2.agreed.send_shift
        k self2 i4) = k self2 i4 ∧
      self2.generation = c.generation ∧ self2.ends = c.ends ∧ self2.bound = c.bound ∧
      self2.opened = c.opened ∧ self2.reopen = c.reopen ∧ self2.now = c.now ∧
      self2.owes = true ∧ self2.tx_base_sum = c.tx_base_sum ∧ self2.tx_max_len = c.tx_max_len ∧
      self2.send = c.send ∧ self2.rtt = c.rtt ∧ self2.rtt_config = c.rtt_config ∧
      self2.sacked = c.sacked ∧ self2.timers = c.timers ∧ self2.reports = c.reports ∧
      self2.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      self2.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      self2.recv.edge = c.recv.edge ∧ self2.recv.buffer = c.recv.buffer ∧
      self2.recv.early = c.recv.early ∧ self2.recv.fin = c.recv.fin ∧
      self2.agreed.send_mss.val ≤ 1460 ∧
      self2.agreed.send_shift.val ≤ 14 ∧ self2.agreed.receive_shift.val ≤ 14 ∧
      self2.congestion.mss = self2.agreed.send_mss ∧ self2.congestion.recover = c.send.iss ∧
      self2.congestion.recovery = .None ∧
      (self2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have h1u64 : (1#u64).val = 1 := rfl
  have hsq : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val := fromU64U32_val seg.seq
  simp only [lift, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 1#u64) (by scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨s1, hs1, -, h1_gen, h1_ends, h1_bnd, h1_op, h1_reop, h1_now, h1_owes, h1_txb, h1_txm,
      -, -, -, h1_snd, h1_rcv, h1_sck, h1_tm, h1_rep, -, h1_smss, -, h1_ss, h1_rs,
      h1_cgm, h1_cgr, h1_cgry, h1_cd⟩ :=
    agree_spec bR bM eR eM
      { c with
        owes := true, has_rx_ack_window := hrx, last_rx_ack_window := lrx,
        last_ack_sent := i2,
        recv := { c.recv with next := i2, irs := i1, urgent := i2 },
        recv_cold := { c.recv_cold with consumed := i2 } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hs1, bind_ok]
  have h1_rtt : s1.rtt = c.rtt ∧ s1.rtt_config = c.rtt_config := by
    unfold arrive.Conn.agree at hs1
    obtain ⟨⟨_, _⟩, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨⟨_, _⟩, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨⟨_, _, _⟩, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨⟨_, _, _, _⟩, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm] at hs1
    obtain rfl := TcpLayerScoreboard.ok_inj hs1
    exact ⟨rfl, rfl⟩
  let eb : conn.Ecn × Bool := match s1.ecn.enabled with | .Off => (.Off, false) | .On => (.On, true)
  rw [bind_eq_ok (v := (eb.1, eb.2)) (by dsimp only [eb]; cases s1.ecn.enabled <;> rfl)]
  simp only [uncurry_apply_pair]
  obtain ⟨b3, hb3, -, -⟩ := has_ok seg.flags arrive.ECE
  obtain ⟨b4, hb4, -, -⟩ := has_ok seg.flags arrive.CWR
  rw [hb3, bind_ok, hb4, bind_ok]
  let a : conn.Agreed :=
    if eb.2 && ecnCond b3 b4
    then { s1.agreed with ecn := conn.Ecn.On } else s1.agreed
  have ha_mss : a.send_mss = s1.agreed.send_mss := by dsimp only [a]; split <;> rfl
  have ha_ss : a.send_shift = s1.agreed.send_shift := by dsimp only [a]; split <;> rfl
  have ha_rs : a.receive_shift = s1.agreed.receive_shift := by dsimp only [a]; split <;> rfl
  rw [bind_eq_ok (v := a) (by dsimp only [a]; split <;> rfl)]
  obtain ⟨m, hm, hcd2⟩ := refresh_cold_mask_spec bR bM eR eM
    { s1 with agreed := a, ecn := { s1.ecn with enabled := eb.1 } }
  rw [hm, bind_ok]
  have hss_lt : a.send_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; rw [ha_ss]; omega
  obtain ⟨i4, hi4, -, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window) a.send_shift
      (UScalar.size .U64) hss_lt rfl)
  rw [hi4, bind_ok]
  refine ⟨_, i4, rfl, h1_gen, h1_ends, h1_bnd, h1_op, h1_reop, h1_now, h1_owes, h1_txb, h1_txm,
    h1_snd, h1_rtt.1, h1_rtt.2, h1_sck, h1_tm, h1_rep,
    by rw [h1_rcv]; dsimp only; omega, by rw [h1_rcv]; dsimp only; omega,
    by rw [h1_rcv], by rw [h1_rcv], by rw [h1_rcv], by rw [h1_rcv],
    by rw [ha_mss]; exact h1_smss, by rw [ha_ss]; exact h1_ss, by rw [ha_rs]; exact h1_rs,
    by rw [ha_mss]; exact h1_cgm, h1_cgr, h1_cgry, (cold_mask_val_and_eq hcd2).trans h1_cd⟩

private theorem arrive_syn_sent_reset_extra {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c s1 : conn.Conn B E) (hrx : Bool) (lrx : U16) (hst : c.state = .SynSent)
    (hs1 : arrive.Conn.reset bR bM eR eM
      { c with owes := true, has_rx_ack_window := hrx, last_rx_ack_window := lrx } = ok s1) :
    s1.opened = c.opened ∧ s1.tx_base_sum = c.tx_base_sum ∧ s1.tx_max_len = c.tx_max_len ∧
    s1.rtt_config = c.rtt_config ∧ s1.rtt = c.rtt := by
  unfold arrive.Conn.reset at hs1
  obtain ⟨⟨s0, b0⟩, hb0, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
  have hb0' : s0 = c.state ∧ b0 = false := by cases h : c.state <;> simp_all [hst]
  rcases hb0' with ⟨rfl, rfl⟩
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
  obtain ⟨b1, hb1, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
  have hb1' : b1 = false := by cases h : c.state <;> simp_all [hst]
  subst hb1'
  obtain ⟨⟨o0, b2⟩, ho0, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
  have ho0' : o0 = c.opened := by cases h : c.opened <;> simp_all
  subst ho0'
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
  obtain ⟨m0, hcr, -⟩ := close_row_spec bR bM eR eM _
  rw [hcr, bind_ok] at hs1
  unfold ring.Ring.clear assemble.Runs.clear at hs1
  simp only [bind_ok] at hs1
  obtain ⟨m2, hm2, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm2, bind_ok] at hs1
  obtain rfl := TcpLayerScoreboard.ok_inj hs1
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Total, named-projection specification for `arrive.Conn.arrive_syn_sent` covering all branches. -/
theorem arrive_syn_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8)
    (hst : c.state = .SynSent)
    (hshift : shift.val ≤ 14)
    (huna_lt : c.send.una.val < 2 ^ 62)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (hbuf_le : c.recv.buffer.len.val ≤ (lw.view c.recv.buffer.storage).length)
    (hbuf_add : c.recv.buffer.len.val + 1 ≤ U64.max)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (htext_lt : seg.text.val < 4294967296) :
    ∃ (rep : arrive.Reply) (c' : conn.Conn B E),
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg shift = ok (rep, c') ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      (c'.state ≠ .Closed → c'.reopen = c.reopen) ∧
      c'.now = c.now ∧
      (c'.state ≠ .Closed → c'.owes = true) ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.rtt_config = c.rtt_config ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      ((∃ hrx lrx, c' = { c with owes := true, has_rx_ack_window := hrx, last_rx_ack_window := lrx }) ∨
       (rep = .None ∧ c'.state = .Closed ∧
        c'.owes = (match c.reset with | .None => false | .Owed _ _ _ _ => true) ∧
        c'.ack_owed = false ∧
        c'.reports.pending = true ∧ c'.reports.close = .Aborted ∧
        c'.timers = conn.Timers.NONE ∧
        c'.send.buffer.start = 0#usize ∧ c'.send.buffer.len = 0#usize ∧ c'.send.fin = .None ∧
        c'.recv.buffer.start = 0#usize ∧ c'.recv.buffer.len = 0#usize ∧
        c'.recv.early.len = 0#usize ∧ c'.sacked.len = 0#usize ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∨
       (rep = .None ∧ c'.state = .Established ∧ c'.ack_owed = true ∧
        c'.send.iss = c.send.iss ∧ c'.send.max = c.send.max ∧
        c'.send.window.val = seg.window.val ∧ c'.send.fin = c.send.fin ∧
        c'.send.buffer = c.send.buffer ∧
        c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
        c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        c'.recv.buffer = c.recv.buffer ∧ c'.recv.early = c.recv.early ∧
        c'.recv.fin = c.recv.fin ∧ c'.sacked = c.sacked ∧
        c'.agreed.send_mss.val ≤ 1460 ∧
        c'.agreed.send_shift.val ≤ 14 ∧ c'.agreed.receive_shift.val ≤ 14 ∧
        c'.congestion.mss = c'.agreed.send_mss ∧ c'.congestion.recover = c.send.iss ∧
        c'.congestion.recovery = .None ∧
        c'.timers.persist = c.timers.persist ∧ c'.timers.time_wait = c.timers.time_wait ∧
        c'.timers.ack = c.timers.ack ∧
        c'.timers.wake.val =
          min c'.timers.retransmit.val (min c'.timers.persist.val
            (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∨
       (rep = .None ∧ c'.state = .SynReceived ∧ c'.ack_owed = true ∧
        c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
        c'.send.next = c.send.iss ∧ c'.send.max = c.send.max ∧
        c'.send.window.val = seg.window.val ∧ c'.send.fin = c.send.fin ∧
        c'.send.buffer = c.send.buffer ∧
        c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
        c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
        c'.recv.edge = c.recv.edge ∧
        c'.recv.buffer = c.recv.buffer ∧ c'.recv.early = c.recv.early ∧
        c'.recv.fin = c.recv.fin ∧ c'.sacked = c.sacked ∧
        c'.agreed.send_mss.val ≤ 1460 ∧
        c'.agreed.send_shift.val ≤ 14 ∧ c'.agreed.receive_shift.val ≤ 14 ∧
        c'.congestion.mss = c'.agreed.send_mss ∧ c'.congestion.recover = c.send.iss ∧
        c'.congestion.recovery = .None ∧
        c'.timers = c.timers ∧ c'.reports = c.reports ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val))) := by
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have hwn : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val :=
    fromU64U16_val seg.window
  unfold arrive.Conn.arrive_syn_sent
  obtain ⟨ba, hba, -, -⟩ := has_ok seg.flags arrive.ACK
  rw [hba, bind_ok]
  cases ba with
  | true =>
    simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
    obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack huna_lt)
    rw [hack, bind_ok]
    by_cases hbad : ((ack <= c.send.iss) || (ack > c.send.max)) = true
    · simp only [hbad, ↓reduceIte]
      obtain ⟨r, hr, -, -⟩ := reset_for_ok seg htext_lt
      rw [hr, bind_ok]
      exact ⟨r, { c with owes := true, has_rx_ack_window := true, last_rx_ack_window := seg.window },
        rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, rfl,
        hbnd, rfl, rfl, rfl, rfl, Or.inl ⟨true, seg.window, rfl⟩⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨br, hbr, -, -⟩ := has_ok seg.flags arrive.RST
      rw [hbr, bind_ok]
      cases br with
      | true =>
        simp only [↓reduceIte]
        by_cases hrg : ((c.send.una < ack) && (ack <= c.send.max)) = true
        · simp only [hrg, ↓reduceIte]
          obtain ⟨s1, hs1, h1_st, h1_gen, h1_ends, h1_bnd, h1_now, h1_owes, h1_ack, -, h1_rp,
              h1_rc, h1_tm, h1_sbs, h1_sbst, h1_sbl, h1_fin, h1_rbs, h1_rbst, h1_rbl,
              h1_er, h1_el, h1_sr, h1_sl, h1_cd⟩ :=
            reset_non_syn_recv_spec bR bM eR eM
              { c with owes := true, has_rx_ack_window := true, last_rx_ack_window := seg.window } (by simp [hst])
          rw [hs1, bind_ok]
          have h1_extra := arrive_syn_sent_reset_extra bR bM eR eM c s1 true seg.window hst hs1
          exact ⟨.None, s1, rfl, h1_gen, h1_ends, h1_bnd, h1_extra.1, fun hne => absurd h1_st hne, h1_now,
            fun hne => absurd h1_st hne, h1_extra.2.1, h1_extra.2.2.1, h1_extra.2.2.2.1,
            by rw [h1_extra.2.2.2.2]; exact hbnd,
            h1_sbs, h1_rbs, h1_er, h1_sr,
            Or.inr (Or.inl ⟨rfl, h1_st, h1_owes, h1_ack, h1_rp, h1_rc, h1_tm, h1_sbst, h1_sbl, h1_fin,
              h1_rbst, h1_rbl, h1_el, h1_sl, h1_cd⟩)⟩
        · simp only [hrg, Bool.false_eq_true, ↓reduceIte]
          exact ⟨.None, { c with owes := true, has_rx_ack_window := true, last_rx_ack_window := seg.window },
            rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl,
            rfl, hbnd, rfl, rfl, rfl, rfl, Or.inl ⟨true, seg.window, rfl⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨bs, hbs, -, -⟩ := has_ok seg.flags arrive.SYN
        rw [hbs, bind_ok]
        cases bs with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨.None, { c with owes := true, has_rx_ack_window := true, last_rx_ack_window := seg.window },
            rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl,
            rfl, hbnd, rfl, rfl, rfl, rfl, Or.inl ⟨true, seg.window, rfl⟩⟩
        | true =>
          simp only [↓reduceIte]
          let k : conn.Conn B E → U64 → Result (arrive.Reply × conn.Conn B E) := fun self2 i4 =>
            if (c.send.una < ack) && (ack <= c.send.max) then do
              let ack1 ← seq.lift_seq self2.send.una seg.ack
              let i5 ← if self2.send.next < ack1 then ok ack1 else ok self2.send.next
              let i6 ← lift (core.convert.num.FromU64U16.from seg.window)
              let self3 ← arrive.Conn.syn_acked bR bM eR eM
                { self2 with
                  state := conn.State.Established,
                  send := { self2.send with
                    una := ack1, next := i5, window := i6,
                    wl1 := self2.recv.irs, wl2 := ack1, max_window := i6 } } seg
              let b5 ← arrive.has seg.flags arrive.URG
              let self4 ← if b5 then arrive.Conn.note_urgent bR bM eR eM self3 seg self3.recv.next else ok self3
              let self5 ← arrive.Conn.offer_window bR bM eR eM { self4 with ack_owed := true, changed := true }
              ok (arrive.Reply.None, self5)
            else do
              let i5 ← lift (core.convert.num.FromU64U16.from seg.window)
              ok (arrive.Reply.None,
                { self2 with
                  state := conn.State.SynReceived, ack_owed := true,
                  send := { self2.send with
                    next := self2.send.iss, window := i5,
                    wl1 := self2.recv.irs, max_window := i4 } })
          obtain ⟨s2, i4, hs2, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_now, h2_owes,
              h2_txb, h2_txm, h2_snd, h2_rtt, h2_rc, h2_sck, h2_tm, h2_rep, h2_irs, h2_nxt,
              h2_ed, h2_rb, h2_re, h2_rf, h2_smss, h2_ss, h2_rs, h2_cgm, h2_cgr, h2_cgry, h2_cd⟩ :=
            arrive_syn_sent_setup bR bM eR eM c mss ws sack_perm seg shift hshift true seg.window (fun b3 b4 =>
              ((b3 && (¬ b4)) && ((c.send.una < ack) && (ack <= c.send.max))) ||
              ((b3 && b4) && (¬ ((c.send.una < ack) && (ack <= c.send.max))))) k
          by_cases hrg : ((c.send.una < ack) && (ack <= c.send.max)) = true
          · obtain ⟨ack1, hack1, -⟩ := ok_of_spec (lift_seq_spec s2.send.una seg.ack (by rw [h2_snd]; exact huna_lt))
            let i5 : U64 := if s2.send.next < ack1 then ack1 else s2.send.next
            obtain ⟨s3, hs3, h3_st, h3_gen, h3_ends, h3_bnd, h3_op, h3_reop, h3_snd, h3_rcv, h3_ag,
                h3_cg, h3_rc, h3_rb, h3_sck, -, -, h3_now, h3_owes, -, h3_cm, h3_txb, h3_txm, -,
                h3_tp, h3_ttw, h3_ta, -, -, h3_tw⟩ :=
              syn_acked_spec bR bM eR eM
                { s2 with
                  state := .Established,
                  send := { s2.send with
                    una := ack1, next := i5,
                    window := core.convert.num.FromU64U16.from seg.window,
                    wl1 := s2.recv.irs, wl2 := ack1,
                    max_window := core.convert.num.FromU64U16.from seg.window } }
                seg (by rw [h2_rc]; exact hvalid) (by rw [h2_rtt]; exact hbnd)
            obtain ⟨b5, hb5, -, -⟩ := has_ok seg.flags arrive.URG
            have hstep4 : ∃ s4 : conn.Conn B E,
                (if b5 then arrive.Conn.note_urgent bR bM eR eM s3 seg s3.recv.next else ok s3) = ok s4 ∧
                s4.state = .Established ∧ s4.generation = c.generation ∧ s4.ends = c.ends ∧
                s4.bound = c.bound ∧ s4.opened = c.opened ∧ s4.reopen = c.reopen ∧
                s4.now = c.now ∧ s4.owes = true ∧ s4.tx_base_sum = c.tx_base_sum ∧
                s4.tx_max_len = c.tx_max_len ∧ s4.rtt_config = c.rtt_config ∧
                (RttProofs.tcp s4.rtt).Bounded ∧ s4.send = s3.send ∧
                s4.recv.irs = s2.recv.irs ∧ s4.recv.next = s2.recv.next ∧
                s4.recv.edge = c.recv.edge ∧ s4.recv.buffer = c.recv.buffer ∧
                s4.recv.early = c.recv.early ∧ s4.recv.fin = c.recv.fin ∧
                s4.sacked = c.sacked ∧ s4.agreed = s2.agreed ∧ s4.congestion = s2.congestion ∧
                s4.timers = s3.timers ∧
                (s4.cold_mask.val &&& conn.COLD_DEFERRED.val) =
                  (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
              cases b5 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨s3, rfl, h3_st, h3_gen.trans h2_gen, h3_ends.trans h2_ends,
                  h3_bnd.trans h2_bnd, h3_op.trans h2_op, h3_reop.trans h2_reop,
                  h3_now.trans h2_now, h3_owes.trans h2_owes, h3_txb.trans h2_txb,
                  h3_txm.trans h2_txm, h3_rc.trans h2_rc, h3_rb, rfl,
                  by rw [h3_rcv], by rw [h3_rcv], by rw [h3_rcv, h2_ed],
                  by rw [h3_rcv, h2_rb], by rw [h3_rcv, h2_re], by rw [h3_rcv, h2_rf],
                  h3_sck.trans h2_sck, h3_ag, h3_cg, rfl, by rw [h3_cm]; exact h2_cd⟩
              | true =>
                simp only [↓reduceIte]
                have hbuf3 : s3.recv.buffer.len.val + 1 ≤ U64.max := by
                  rw [h3_rcv, h2_rb]; exact hbuf_add
                have hbase3 : s3.recv.next.val < 2 ^ 62 := by
                  rw [h3_rcv]
                  dsimp only
                  have : seg.seq.val < 2 ^ 32 := by scalar_tac
                  omega
                obtain ⟨s4, hs4, h4_st, h4_gen, h4_ends, h4_bnd, h4_op, h4_reop, h4_snd,
                    h4_irs, h4_nxt, h4_ed, h4_rb, h4_re, h4_rf, h4_ag, h4_cg, h4_rtt, h4_rc,
                    h4_sck, -, -, h4_now, h4_owes, -, h4_txb, h4_txm, h4_tm, h4_cd⟩ :=
                  note_urgent_spec bR bM eR eM s3 seg s3.recv.next hbuf3 hbase3
                rw [hs4]
                exact ⟨s4, rfl, h4_st.trans h3_st, h4_gen.trans (h3_gen.trans h2_gen),
                  h4_ends.trans (h3_ends.trans h2_ends), h4_bnd.trans (h3_bnd.trans h2_bnd),
                  h4_op.trans (h3_op.trans h2_op), h4_reop.trans (h3_reop.trans h2_reop),
                  h4_now.trans (h3_now.trans h2_now), h4_owes.trans (h3_owes.trans h2_owes),
                  h4_txb.trans (h3_txb.trans h2_txb), h4_txm.trans (h3_txm.trans h2_txm),
                  h4_rc.trans (h3_rc.trans h2_rc), by rw [h4_rtt]; exact h3_rb, h4_snd,
                  by rw [h4_irs, h3_rcv], by rw [h4_nxt, h3_rcv],
                  by rw [h4_ed, h3_rcv, h2_ed], by rw [h4_rb, h3_rcv, h2_rb],
                  by rw [h4_re, h3_rcv, h2_re], by rw [h4_rf, h3_rcv, h2_rf],
                  h4_sck.trans (h3_sck.trans h2_sck), h4_ag.trans h3_ag, h4_cg.trans h3_cg,
                  h4_tm, h4_cd.trans (by rw [h3_cm]; exact h2_cd)⟩
            obtain ⟨s4, hs4, h4_st, h4_gen, h4_ends, h4_bnd, h4_op, h4_reop, h4_now, h4_owes,
                h4_txb, h4_txm, h4_rc, h4_rb, h4_snd, h4_irs, h4_nxt, h4_ed, h4_rbuf, h4_re,
                h4_rf, h4_sck, h4_ag, h4_cg, h4_tm, h4_cd⟩ := hstep4
            have hkept4 : (s4.recv.edge.val - s4.recv.next.val) + s4.agreed.send_mss.val ≤ U64.max := by
              rw [h4_ed, h4_ag]
              have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
              have hmax : U64.max = 18446744073709551615 := by rw [U64.max_eq]
              omega
            have hnxt4 : s4.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max := by
              rw [h4_nxt]
              have hmax : U64.max = 18446744073709551615 := by rw [U64.max_eq]
              have : seg.seq.val < 2 ^ 32 := by scalar_tac
              omega
            obtain ⟨edge', hoff, -, hnxt_le_ed, -⟩ :=
              offer_window_spec bR bM eR eM lw { s4 with ack_owed := true, changed := true }
                (by rw [h4_rbuf]; exact hbuf_le) (by rw [h4_ag]; exact h2_rs) hkept4 hnxt4
            have hk_eq : k s2 i4 = ok (.None,
                { s4 with ack_owed := true, changed := true, recv := { s4.recv with edge := edge' } }) := by
              dsimp only [k]
              simp only [hrg, ↓reduceIte]
              rw [hack1, bind_ok]
              rw [bind_eq_ok (v := i5) (by dsimp only [i5]; split <;> rfl)]
              simp only [lift, bind_ok]
              rw [hs3, bind_ok, hb5, bind_ok, hs4, bind_ok, hoff, bind_ok]
            refine ⟨.None, _, hs2.trans hk_eq, h4_gen, h4_ends, h4_bnd, h4_op, fun _ => h4_reop, h4_now, fun _ => h4_owes,
              h4_txb, h4_txm, h4_rc, h4_rb,
              by rw [h4_snd, h3_snd]; dsimp only; rw [h2_snd],
              by rw [h4_rbuf], by rw [h4_re], by rw [h4_sck],
              Or.inr (Or.inr (Or.inl ⟨rfl, h4_st, rfl,
                by rw [h4_snd, h3_snd]; dsimp only; rw [h2_snd],
                by rw [h4_snd, h3_snd]; dsimp only; rw [h2_snd],
                by rw [h4_snd, h3_snd]; exact hwn,
                by rw [h4_snd, h3_snd]; dsimp only; rw [h2_snd],
                by rw [h4_snd, h3_snd]; dsimp only; rw [h2_snd],
                by rw [h4_irs]; exact h2_irs, by rw [h4_nxt]; exact h2_nxt,
                hnxt_le_ed, h4_rbuf, h4_re, h4_rf, h4_sck,
                by rw [h4_ag]; exact h2_smss, by rw [h4_ag]; exact h2_ss,
                by rw [h4_ag]; exact h2_rs, by rw [h4_cg, h4_ag]; exact h2_cgm,
                by rw [h4_cg]; exact h2_cgr, by rw [h4_cg]; exact h2_cgry,
                by rw [h4_tm, h3_tp, h2_tm], by rw [h4_tm, h3_ttw, h2_tm],
                by rw [h4_tm, h3_ta, h2_tm], by rw [h4_tm]; exact h3_tw, h4_cd⟩))⟩
          · have hk_eq : k s2 i4 = ok (.None,
                { s2 with
                  state := conn.State.SynReceived, ack_owed := true,
                  send := { s2.send with
                    next := s2.send.iss,
                    window := core.convert.num.FromU64U16.from seg.window,
                    wl1 := s2.recv.irs, max_window := i4 } }) := by
              dsimp only [k]
              simp only [hrg, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
            refine ⟨.None, _, hs2.trans hk_eq, h2_gen, h2_ends, h2_bnd, h2_op, fun _ => h2_reop, h2_now, fun _ => h2_owes,
              h2_txb, h2_txm, h2_rc, by rw [h2_rtt]; exact hbnd,
              by dsimp only; rw [h2_snd], by rw [h2_rb], by rw [h2_re], by rw [h2_sck],
              Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl,
                by dsimp only; rw [h2_snd], by dsimp only; rw [h2_snd],
                by dsimp only; rw [h2_snd], by dsimp only; rw [h2_snd],
                hwn, by dsimp only; rw [h2_snd], by dsimp only; rw [h2_snd],
                h2_irs, h2_nxt, h2_ed, h2_rb, h2_re, h2_rf, h2_sck,
                h2_smss, h2_ss, h2_rs, h2_cgm, h2_cgr, h2_cgry, h2_tm, h2_rep, h2_cd⟩))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    obtain ⟨br, hbr, -, -⟩ := has_ok seg.flags arrive.RST
    rw [hbr, bind_ok]
    cases br with
    | true =>
      simp only [↓reduceIte]
      exact ⟨.None, { c with owes := true, has_rx_ack_window := c.has_rx_ack_window, last_rx_ack_window := c.last_rx_ack_window },
        rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl,
        rfl, hbnd, rfl, rfl, rfl, rfl, Or.inl ⟨c.has_rx_ack_window, c.last_rx_ack_window, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨bs, hbs, -, -⟩ := has_ok seg.flags arrive.SYN
      rw [hbs, bind_ok]
      cases bs with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨.None, { c with owes := true, has_rx_ack_window := c.has_rx_ack_window, last_rx_ack_window := c.last_rx_ack_window },
          rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl,
          rfl, hbnd, rfl, rfl, rfl, rfl, Or.inl ⟨c.has_rx_ack_window, c.last_rx_ack_window, rfl⟩⟩
      | true =>
        simp only [↓reduceIte]
        let k : conn.Conn B E → U64 → Result (arrive.Reply × conn.Conn B E) := fun self2 i4 => do
          let i5 ← lift (core.convert.num.FromU64U16.from seg.window)
          ok (arrive.Reply.None,
            { self2 with
              state := conn.State.SynReceived, ack_owed := true,
              send := { self2.send with
                next := self2.send.iss, window := i5,
                wl1 := self2.recv.irs, max_window := i4 } })
        obtain ⟨s2, i4, hs2, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_now, h2_owes,
            h2_txb, h2_txm, h2_snd, h2_rtt, h2_rc, h2_sck, h2_tm, h2_rep, h2_irs, h2_nxt,
            h2_ed, h2_rb, h2_re, h2_rf, h2_smss, h2_ss, h2_rs, h2_cgm, h2_cgr, h2_cgry, h2_cd⟩ :=
          arrive_syn_sent_setup bR bM eR eM c mss ws sack_perm seg shift hshift c.has_rx_ack_window c.last_rx_ack_window (fun b3 b4 =>
            ((b3 && (¬ b4)) && false) || ((b3 && b4) && decide (¬ False))) k
        have hk_eq : k s2 i4 = ok (.None,
            { s2 with
              state := conn.State.SynReceived, ack_owed := true,
              send := { s2.send with
                next := s2.send.iss,
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := s2.recv.irs, max_window := i4 } }) := by
          dsimp only [k]; simp only [lift, bind_ok]
        refine ⟨.None, _, hs2.trans hk_eq, h2_gen, h2_ends, h2_bnd, h2_op, fun _ => h2_reop, h2_now, fun _ => h2_owes,
          h2_txb, h2_txm, h2_rc, by rw [h2_rtt]; exact hbnd,
          by dsimp only; rw [h2_snd], by rw [h2_rb], by rw [h2_re], by rw [h2_sck],
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl,
            by dsimp only; rw [h2_snd], by dsimp only; rw [h2_snd],
            by dsimp only; rw [h2_snd], by dsimp only; rw [h2_snd],
            hwn, by dsimp only; rw [h2_snd], by dsimp only; rw [h2_snd],
            h2_irs, h2_nxt, h2_ed, h2_rb, h2_re, h2_rf, h2_sck,
            h2_smss, h2_ss, h2_rs, h2_cgm, h2_cgr, h2_cgry, h2_tm, h2_rep, h2_cd⟩))⟩

theorem time_wait_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ b : Bool, conn.Conn.time_wait_due bR bM eR eM c now = ok b ∧
      (b = true ↔ c.state = .TimeWait ∧
        (seq.reached c.timers.time_wait now = ok true ∨
         (now = seq.FAR ∧ c.reopen.tw_at_far = true))) := by
  unfold conn.Conn.time_wait_due
  cases hst : c.state with
  | TimeWait =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨b1, hb1⟩ : ∃ b1 : Bool, seq.reached c.timers.time_wait now = ok b1 := by
      unfold seq.reached; exact ⟨_, rfl⟩
    rw [hb1, bind_ok]
    cases b1 with
    | true =>
      exact ⟨true, by simp, by simp [hb1]⟩
    | false =>
      refine ⟨(now = seq.FAR) && c.reopen.tw_at_far, by simp, ?_⟩
      simp [hb1]
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    exact ⟨false, by simp, by simp⟩

/-- Total specification of `Tcp.row_would_owe_reset`: whenever a slot holds a row
with `send.una.val < 2 ^ 62`, `row_would_owe_reset` always succeeds and returning
`true` witnesses the exact v2 `controlOnly` reset/close-on-tick condition, while
returning `false` implies `RST` is set OR no close-on-tick timer is due AND no
reset will be owed in `Closed`/`Listen`/`SynSent`/`SynReceived`. -/
theorem row_would_owe_reset_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (at' : Usize) (seg : arrive.Seg) (now : U64)
    (huna : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok (some row) →
      row.send.una.val < 2 ^ 62)
    (hrow : ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok o) :
    ∃ b : Bool, Tcp.row_would_owe_reset mem s at' seg now = ok b ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok (some row) →
        b = true →
        (seg.flags &&& arrive.RST) = 0#u8 ∧
        (row.state = .TimeWait ∨
         (seq.reached row.timers.retransmit now = ok true ∧ row.send.una.val < row.send.max.val) ∨
         seq.reached row.user_timeout_at now = ok true ∨
         row.state = .Closed ∨
         (row.state = .Listen ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8) ∨
         (row.state = .SynSent ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8) ∨
         (row.state = .SynReceived ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8))) ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok (some row) →
        b = false →
        (seg.flags &&& arrive.RST) ≠ 0#u8 ∨
        (conn.Conn.time_wait_due
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row now = ok false ∧
         (seq.reached row.timers.retransmit now = ok false ∨ row.send.max.val ≤ row.send.una.val) ∧
         seq.reached row.user_timeout_at now = ok false ∧
         row.state ≠ .Closed ∧
         (row.state = .Listen → (seg.flags &&& arrive.ACK) = 0#u8) ∧
         (row.state = .SynSent → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
           ∃ ack, seq.lift_seq row.send.una seg.ack = ok ack ∧
             ¬ (ack.val ≤ row.send.iss.val ∨ row.send.max.val < ack.val)) ∧
         (row.state = .SynReceived → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
           ∃ ack, seq.lift_seq row.send.una seg.ack = ok ack ∧
             row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val))) := by
  unfold Tcp.row_would_owe_reset
  obtain ⟨o, ho⟩ := hrow
  rw [ho, bind_ok]
  cases o with
  | none =>
    exact ⟨false, rfl,
      fun _ h => absurd (TcpLayerScoreboard.ok_inj h) (by simp),
      fun _ h => absurd (TcpLayerScoreboard.ok_inj h) (by simp)⟩
  | some row =>
    dsimp only
    obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok seg.flags arrive.RST
    rw [hbr, bind_ok]
    cases br with
    | true =>
      simp only [↓reduceIte]
      refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
      obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
      exact Or.inl (hbr_t.mp rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrst0 : (seg.flags &&& arrive.RST) = 0#u8 := hbr_f.mp rfl
      obtain ⟨b1, hb1, hb1_iff⟩ := time_wait_due_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now
      obtain ⟨b2, hb2⟩ : ∃ b2 : Bool, seq.reached row.timers.retransmit now = ok b2 := by
        unfold seq.reached; exact ⟨_, rfl⟩
      obtain ⟨b3, hb3⟩ : ∃ b3 : Bool, seq.reached row.user_timeout_at now = ok b3 := by
        unfold seq.reached; exact ⟨_, rfl⟩
      rw [hb1, bind_ok, hb2, bind_ok, hb3, bind_ok]
      by_cases hmay : ((b1 || (b2 && (row.send.max > row.send.una))) || b3) = true
      · simp only [hmay, ↓reduceIte]
        refine ⟨true, rfl, fun row' h _ => ?_, fun _ _ h => absurd h (by decide)⟩
        obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
        refine ⟨hrst0, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmay
        rcases hmay with (rfl | ⟨rfl, hgt⟩) | rfl
        · exact Or.inl (hb1_iff.mp rfl).1
        · exact Or.inr (Or.inl ⟨hb2, hgt⟩)
        · exact Or.inr (Or.inr (Or.inl hb3))
      · simp only [hmay, ↓reduceIte]
        have hmay_f : b1 = false ∧ (b2 = false ∨ row.send.max.val ≤ row.send.una.val) ∧ b3 = false := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hmay
          have hb1f : b1 = false := by cases b1 <;> simp_all
          have hb3f : b3 = false := by cases b3 <;> simp_all
          refine ⟨hb1f, ?_, hb3f⟩
          cases b2 with
          | false => exact Or.inl rfl
          | true =>
            have hng : ¬ (row.send.una.val < row.send.max.val) := hmay.1.2 rfl
            exact Or.inr (by omega)
        have htw_f : conn.Conn.time_wait_due
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row now = ok false := by rwa [hmay_f.1] at hb1
        have hret_f : seq.reached row.timers.retransmit now = ok false ∨ row.send.max.val ≤ row.send.una.val :=
          hmay_f.2.1.elim (fun h => Or.inl (by rwa [h] at hb2)) Or.inr
        have hut_f : seq.reached row.user_timeout_at now = ok false := by rwa [hmay_f.2.2] at hb3
        cases hst : row.state with
        | Closed =>
          refine ⟨true, rfl, fun row' h _ => ?_, fun _ _ h => absurd h (by decide)⟩
          obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
          exact ⟨hrst0, Or.inr (Or.inr (Or.inr (Or.inl hst)))⟩
        | Listen =>
          dsimp only
          obtain ⟨ba, hba, hba_t, hba_f⟩ := has_ok seg.flags arrive.ACK
          rw [hba]
          refine ⟨ba, rfl, fun row' h hbt => ?_, fun row' h hbf => ?_⟩
          · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            exact ⟨hrst0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hst, hba_t.mp hbt⟩))))⟩
          · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            exact Or.inr ⟨htw_f, hret_f, hut_f, (by rw [hst]; intro hc; cases hc), fun _ => hba_f.mp hbf,
              (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc)⟩
        | SynSent =>
          dsimp only
          obtain ⟨ba, hba, hba_t, hba_f⟩ := has_ok seg.flags arrive.ACK
          rw [hba, bind_ok]
          cases ba with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
            obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            have ha0 : (seg.flags &&& arrive.ACK) = 0#u8 := hba_f.mp rfl
            exact Or.inr ⟨htw_f, hret_f, hut_f, (by rw [hst]; intro hc; cases hc),
              (fun hc => by rw [hst] at hc; cases hc),
              (fun _ hne => False.elim (hne ha0)), (fun hc => by rw [hst] at hc; cases hc)⟩
          | true =>
            simp only [↓reduceIte]
            obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec row.send.una seg.ack (huna row ho))
            rw [hack, bind_ok]
            refine ⟨(ack <= row.send.iss) || (ack > row.send.max), rfl, fun row' h _ => ?_, fun row' h hbf => ?_⟩
            · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
              exact ⟨hrst0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hst, hba_t.mp rfl⟩)))))⟩
            · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
              refine Or.inr ⟨htw_f, hret_f, hut_f, (by rw [hst]; intro hc; cases hc),
                (fun hc => by rw [hst] at hc; cases hc), (fun _ _ => ⟨ack, hack, ?_⟩),
                (fun hc => by rw [hst] at hc; cases hc)⟩
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbf
              intro hbad
              rcases hbad with h1 | h2
              · exact hbf.1 (by scalar_tac)
              · exact hbf.2 (by scalar_tac)
        | SynReceived =>
          dsimp only
          obtain ⟨ba, hba, hba_t, hba_f⟩ := has_ok seg.flags arrive.ACK
          rw [hba, bind_ok]
          cases ba with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
            obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            have ha0 : (seg.flags &&& arrive.ACK) = 0#u8 := hba_f.mp rfl
            exact Or.inr ⟨htw_f, hret_f, hut_f, (by rw [hst]; intro hc; cases hc),
              (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc),
              (fun _ hne => False.elim (hne ha0))⟩
          | true =>
            simp only [↓reduceIte]
            obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec row.send.una seg.ack (huna row ho))
            rw [hack, bind_ok]
            refine ⟨¬ ((row.send.una < ack) && (ack <= row.send.max)), rfl, fun row' h _ => ?_, fun row' h hbf => ?_⟩
            · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
              exact ⟨hrst0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hst, hba_t.mp rfl⟩)))))⟩
            · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
              refine Or.inr ⟨htw_f, hret_f, hut_f, (by rw [hst]; intro hc; cases hc),
                (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc),
                (fun _ _ => ⟨ack, hack, ?_⟩)⟩
              simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hbf
              exact ⟨by scalar_tac, by scalar_tac⟩
        | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
          obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
          exact Or.inr ⟨htw_f, hret_f, hut_f, (by rw [hst]; intro hc; cases hc),
            (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc),
            (fun hc => by rw [hst] at hc; cases hc)⟩

end TcpLayerTopHandshakeSynSentSpecs
