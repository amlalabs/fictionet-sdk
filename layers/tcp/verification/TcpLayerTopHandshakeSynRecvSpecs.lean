import TcpLayerTopHandshakeTickSpecs
import TcpLayerTopCloseArriveAckOfSynSpec

/-! # Phase 1 (`Handshake`) per-function `*_spec` lemmas for `SYN-RECEIVED` arrival

Pure, 2G-stable Aeneas `*_spec` lemmas (named projections only, zero `TcpTopRel`
dependence) for `arrive_open_general` / `arrive_ack` / `arrive_text` on `SynReceived`:
* `restore_time_wait_spec`, `reset_syn_recv_spec`
* `owe_challenge_ack_spec`, `arrive_reset_syn_recv_spec`
* `time_wait_again_non_tw_spec`
* `paws_rejects_fields_spec`, `paws_rejects_spec`
* `update_window_scaled_spec`, `update_window_spec`
* `seq_arm_spec`, `set_ack_spec`, `text_taken_delayed_spec`, `text_taken_spec`
* `arrive_fin_syn_recv_spec`, `after_ack_syn_recv_spec`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec lift_seq_spec in_window_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeSynSentSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Local helpers -/

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

private theorem far_val : seq.FAR.val = U64.max := by
  simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]

private theorem sat_add_u64_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

private theorem sat_add_u8_val (a b : U8) :
    (core.num.U8.saturating_add a b).val = min (a.val + b.val) U8.max := by
  unfold core.num.U8.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U8 = U8.max := by scalar_tac
  rw [hmax]
  change min U8.max (a.val + b.val) % 2 ^ UScalarTy.U8.numBits = min (a.val + b.val) U8.max
  have hlt : min U8.max (a.val + b.val) < 2 ^ UScalarTy.U8.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

private theorem sub0_spec (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  unfold seq.sub0
  exact ⟨core.num.U64.saturating_sub a b, rfl, TcpLayerScoreboard.sat_val a b⟩

private theorem has_spec (flags bit : U8) :
    ∃ b : Bool, arrive.has flags bit = ok b ∧
      (b = true ↔ (flags &&& bit) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& bit) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨(flags &&& bit) != 0#u8, rfl, ?_, ?_⟩
  · simp [bne_iff_ne]
  · simp [bne_eq_false_iff_eq]

private theorem cold_mask_val_and_eq {m1 m2 : U8}
    (h : (m1 &&& conn.COLD_DEFERRED) = (m2 &&& conn.COLD_DEFERRED)) :
    (m1.val &&& conn.COLD_DEFERRED.val) = (m2.val &&& conn.COLD_DEFERRED.val) := by
  have hv := congrArg UScalar.val h
  simpa [UScalar.val_and] using hv

private theorem and_eq_far_iff (a b : U64) :
    (a &&& b) = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  constructor
  · intro h
    have hbv : (a.bv &&& b.bv) = seq.FAR.bv := congrArg UScalar.bv h
    have hfar : seq.FAR.bv = BitVec.allOnes 64 := by
      simp [seq.FAR, core.num.U64.MAX]; decide
    rw [hfar] at hbv
    have ha : a.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.1
    have hb : b.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.2
    exact ⟨UScalar.eq_of_val_eq (by change a.bv.toNat = seq.FAR.bv.toNat; rw [ha, hfar]),
           UScalar.eq_of_val_eq (by change b.bv.toNat = seq.FAR.bv.toNat; rw [hb, hfar])⟩
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    change (seq.FAR.bv &&& seq.FAR.bv).toNat = seq.FAR.bv.toNat
    simp

/-! ## `restore_time_wait` and `reset` on `SynReceived` -/

abbrev restore_time_wait_spec := @TcpLayerTopHandshakeSynSentSpecs.restore_time_wait_spec

theorem reset_syn_recv_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hst : c.state = .SynReceived) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.reset bR bM eR eM c = ok c' ∧
      ColdMaskSound c' ∧
      (c.reopen.from_tw = true → c.reopen.saved.active = true →
        arrive.Conn.restore_time_wait bR bM eR eM c = ok c') ∧
      (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) → c.opened = .Passive →
        ∃ (m : U8) (rs : conn.ReopenState),
          c' = { c with
            state := .Listen,
            ack_owed := false,
            changed := true,
            keep_alive_owed := conn.KeepAlive.No,
            cold_mask := m,
            timers := conn.Timers.NONE,
            send := { c.send with
              buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
              fin := .None },
            recv := { c.recv with
              buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
              fin := false,
              early := { c.recv.early with len := 0#usize } },
            keep_alive_at := seq.FAR,
            user_timeout_at := seq.FAR,
            reopen := rs } ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧
          rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false) ∧
      (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) → c.opened = .Active →
        ∃ (m : U8) (rs : conn.ReopenState),
          c' = { c with
            state := .Closed,
            owes := match c.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true,
            ack_owed := false,
            changed := true,
            keep_alive_owed := conn.KeepAlive.No,
            cold_mask := m,
            timers := conn.Timers.NONE,
            send := { c.send with
              buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
              fin := .None },
            recv := { c.recv with
              buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
              early := { c.recv.early with len := 0#usize } },
            keep_alive_at := seq.FAR,
            user_timeout_at := seq.FAR,
            reports := { c.reports with close := .Refused, pending := true },
            reopen := rs,
            sacked := { c.sacked with len := 0#usize } } ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧
          rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false) := by
  have hst_c : ({ c with state := conn.State.SynReceived } : conn.Conn B E) = c := by
    cases c; cases hst; rfl
  have hrun_eq :
      arrive.Conn.reset bR bM eR eM c =
      (if (true && c.reopen.from_tw) && c.reopen.saved.active then
        arrive.Conn.restore_time_wait bR bM eR eM { c with state := conn.State.SynReceived }
      else do
        let b1 ← ok true
        let (o, b2) ← match c.opened with
          | conn.Opened.Active => ok (conn.Opened.Active, false)
          | conn.Opened.Passive => ok (conn.Opened.Passive, true)
        let self1 ← if b1 && b2 then
            arrive.Conn.listen_again bR bM eR eM { c with state := conn.State.SynReceived, opened := o }
          else do
            let b3 ← ok true
            let cr ← if b3 then ok conn.CloseReport.Refused else ok conn.CloseReport.Aborted
            let self2 ← arrive.Conn.close_row bR bM eR eM
              { c with
                state := conn.State.SynReceived, opened := o,
                reports := { c.reports with close := cr, pending := true } }
            let r ← ring.Ring.clear bR bM self2.send.buffer
            let r1 ← ring.Ring.clear bR bM self2.recv.buffer
            let r2 ← assemble.Runs.clear eR eM self2.recv.early
            let r3 ← assemble.Runs.clear eR eM self2.sacked
            ok { self2 with
              send := { self2.send with buffer := r },
              recv := { self2.recv with buffer := r1, early := r2 },
              sacked := r3 }
        let self2 ← conn.Conn.refresh_cold_mask bR bM eR eM self1
        ok { self2 with changed := true }) := by
    unfold arrive.Conn.reset
    apply bind_ok_congr (a := (conn.State.SynReceived, true))
    · rw [hst]
    · rfl
  rw [hrun_eq]
  simp only [Bool.true_and]
  by_cases htw : (c.reopen.from_tw && c.reopen.saved.active) = true
  · simp only [htw, ↓reduceIte, hst_c]
    obtain ⟨m, tws, -, hrtw, -, hcms, -⟩ := restore_time_wait_spec bR bM eR eM c
    have htw_p : c.reopen.from_tw = true ∧ c.reopen.saved.active = true := Bool.and_eq_true _ _ |>.mp htw
    exact ⟨_, hrtw, hcms, fun _ _ => hrtw,
      fun h _ => absurd htw_p h, fun h _ => absurd htw_p h⟩
  · have htw_f : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) := by
      intro ⟨h1, h2⟩; exact htw (by simp [h1, h2])
    simp only [htw, ↓reduceIte, bind_ok]
    have hop_cases : c.opened = .Passive ∨ c.opened = .Active := by
      cases c.opened
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases hop_cases with hop | hop
    · have hmatch : (match c.opened with
          | conn.Opened.Active => ok (conn.Opened.Active, false)
          | conn.Opened.Passive => ok (conn.Opened.Passive, true)) = ok (conn.Opened.Passive, true) := by
        rw [hop]
      rw [hmatch, bind_ok]
      simp only [uncurry_apply_pair, Bool.and_self, ↓reduceIte]
      have hc_id : ({ c with state := conn.State.SynReceived, opened := conn.Opened.Passive } : conn.Conn B E) = c := by
        cases c; cases hst; cases hop; rfl
      rw [hc_id]
      obtain ⟨m1, rs, hla, hm1_def, hrs_ft, hrs_tw, hrs_act⟩ := listen_again_spec bR bM eR eM c
      rw [hla, bind_ok]
      obtain ⟨m2, hm2, hm2_def⟩ := refresh_cold_mask_spec bR bM eR eM _
      have hcms := refresh_cold_mask_sound bR bM eR eM _ m2 hm2
      rw [hm2, bind_ok]
      refine ⟨_, rfl, hcms, (fun h1 h2 => absurd ⟨h1, h2⟩ htw_f),
        (fun _ _ => ⟨m2, rs, rfl, (cold_mask_val_and_eq hm2_def).trans hm1_def, hrs_ft, hrs_tw, hrs_act⟩),
        (fun _ ha => by rw [hop] at ha; cases ha)⟩
    · have hmatch : (match c.opened with
          | conn.Opened.Active => ok (conn.Opened.Active, false)
          | conn.Opened.Passive => ok (conn.Opened.Passive, true)) = ok (conn.Opened.Active, false) := by
        rw [hop]
      rw [hmatch, bind_ok]
      simp only [uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hc_id : ({ c with
          state := conn.State.SynReceived, opened := conn.Opened.Active,
          reports := { c.reports with close := conn.CloseReport.Refused, pending := true } } : conn.Conn B E) =
          { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } } := by
        cases c; cases hst; cases hop; rfl
      rw [hc_id]
      obtain ⟨m1, rs, hcr, hm1_def, hrs_ft, hrs_tw, hrs_act⟩ := close_row_spec bR bM eR eM
        { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } }
      rw [hcr, bind_ok]
      unfold ring.Ring.clear assemble.Runs.clear
      simp only [bind_ok]
      obtain ⟨m2, hm2, hm2_def⟩ := refresh_cold_mask_spec bR bM eR eM _
      have hcms := refresh_cold_mask_sound bR bM eR eM _ m2 hm2
      rw [hm2, bind_ok]
      refine ⟨_, rfl, hcms, (fun h1 h2 => absurd ⟨h1, h2⟩ htw_f),
        (fun _ hp => by rw [hop] at hp; cases hp),
        (fun _ _ => ⟨m2, rs, rfl, (cold_mask_val_and_eq hm2_def).trans hm1_def, hrs_ft, hrs_tw, hrs_act⟩)⟩

/-! ## `owe_challenge_ack` and `arrive_reset` -/

theorem owe_challenge_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (ackOwed : Bool) (wms : U64) (cnt : U32),
      conn.Conn.owe_challenge_ack bR bM eR eM c =
        ok { c with
          ack_owed := ackOwed,
          challenge := { c.challenge with window_ms := wms, count := cnt } } ∧
      (c.challenge.count.val ≤ c.challenge.limit.val → cnt.val ≤ c.challenge.limit.val) ∧
      (c.ack_owed = true → ackOwed = true) := by
  unfold conn.Conn.owe_challenge_ack
  obtain ⟨el, hel, -⟩ := sub0_spec c.now c.challenge.window_ms
  rw [hel, bind_ok]
  let fresh := (c.challenge.count = 0#u32) || (el >= c.challenge.interval_ms)
  let wms : U64 := if fresh then c.now else c.challenge.window_ms
  let cnt0 : U32 := if fresh then 0#u32 else c.challenge.count
  have h1 : (if ((c.challenge.count = 0#u32) || (el >= c.challenge.interval_ms)) = true
      then ok (c.now, 0#u32) else ok (c.challenge.window_ms, c.challenge.count)) = ok (wms, cnt0) := by
    dsimp only [wms, cnt0, fresh]; split <;> rfl
  rw [h1, bind_ok]; simp only [uncurry_apply_pair]
  by_cases hlt : cnt0 < c.challenge.limit
  · simp only [hlt, ↓reduceIte]
    have hlt_v : cnt0.val < c.challenge.limit.val := hlt
    have hmax : cnt0.val + 1 ≤ UScalar.max .U32 := by
      have hlim : c.challenge.limit.val ≤ UScalar.max .U32 := by scalar_tac
      omega
    obtain ⟨cnt1, hcnt1, hcnt1_v⟩ := ok_of_spec (UScalar.add_spec (x := cnt0) (y := 1#u32) hmax)
    rw [hcnt1, bind_ok]
    have h1u : (1#u32).val = 1 := rfl
    exact ⟨true, wms, cnt1, rfl, fun _ => by omega, fun _ => rfl⟩
  · simp only [hlt, ↓reduceIte]
    refine ⟨c.ack_owed, wms, cnt0, rfl, fun hle => ?_, fun h => h⟩
    dsimp only [cnt0]; split
    · exact Nat.zero_le _
    · exact hle

theorem arrive_reset_syn_recv_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sequence : U32)
    (hst : c.state = .SynReceived)
    (hrnxt_lt : c.recv.next.val < 2 ^ 62) :
    ∃ (pos : U64) (inWin : Bool) (c' : conn.Conn B E),
      seq.lift_seq c.recv.next sequence = ok pos ∧
      inWin = decide (c.recv.next.val ≤ pos.val ∧ pos.val < max c.recv.next.val c.recv.edge.val) ∧
      arrive.Conn.arrive_reset bR bM eR eM c sequence = ok c' ∧
      (pos = c.recv.next → arrive.Conn.reset bR bM eR eM c = ok c') ∧
      (pos ≠ c.recv.next → inWin = false → c' = c) ∧
      (pos ≠ c.recv.next → inWin = true →
        ∃ c1, conn.Conn.owe_challenge_ack bR bM eR eM c = ok c1 ∧
          c' = if c1.ack_owed then { c1 with owes := true } else c1) := by
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next sequence hrnxt_lt)
  let inWin := decide (c.recv.next.val ≤ pos.val ∧ pos.val < max c.recv.next.val c.recv.edge.val)
  by_cases heq : pos = c.recv.next
  · obtain ⟨c', hc', -⟩ := reset_syn_recv_spec bR bM eR eM c hst
    refine ⟨pos, inWin, c', hpos, rfl, ?_, fun _ => hc', fun hne _ => absurd heq hne,
      fun hne _ => absurd heq hne⟩
    unfold arrive.Conn.arrive_reset; rw [hpos, bind_ok]; simp only [heq, ↓reduceIte]; exact hc'
  · obtain ⟨win, hwin, hwin_v⟩ := sub0_spec c.recv.edge c.recv.next
    have hsum_lt : c.recv.next.val + win.val < 2 ^ 64 := by
      have hn : c.recv.next.val < 2 ^ 64 := by scalar_tac
      have he : c.recv.edge.val < 2 ^ 64 := by scalar_tac
      omega
    obtain ⟨b, hb, hb_eq⟩ := ok_of_spec (in_window_spec c.recv.next win pos hsum_lt)
    have hb_in : b = inWin := by
      rw [hb_eq]; dsimp only [inWin]
      have hmax : c.recv.next.val + win.val = max c.recv.next.val c.recv.edge.val := by omega
      rw [hmax]
    cases hb_val : b with
    | false =>
      have hin_f : inWin = false := hb_in ▸ hb_val
      refine ⟨pos, inWin, c, hpos, rfl, ?_, fun h => absurd h heq, fun _ _ => rfl,
        fun _ h => absurd h (by rw [hin_f]; decide)⟩
      unfold arrive.Conn.arrive_reset conn.Conn.receive_window
      rw [hpos, bind_ok]; simp only [heq, ↓reduceIte]
      rw [hwin, bind_ok, hb, hb_val, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      have hin_t : inWin = true := hb_in ▸ hb_val
      obtain ⟨ackOwed, wms, cnt, hc1, -⟩ := owe_challenge_ack_spec bR bM eR eM c
      let c1 : conn.Conn B E :=
        { c with ack_owed := ackOwed, challenge := { c.challenge with window_ms := wms, count := cnt } }
      refine ⟨pos, inWin, (if c1.ack_owed then { c1 with owes := true } else c1), hpos, rfl, ?_,
        fun h => absurd h heq, fun _ h => absurd h (by rw [hin_t]; decide),
        fun _ _ => ⟨c1, hc1, rfl⟩⟩
      unfold arrive.Conn.arrive_reset conn.Conn.receive_window
      rw [hpos, bind_ok]; simp only [heq, ↓reduceIte]
      rw [hwin, bind_ok, hb, hb_val, bind_ok]; simp only [↓reduceIte]
      rw [hc1, bind_ok]; dsimp only [c1]; split <;> rfl

/-! ## `time_wait_again`, `paws_rejects` -/

theorem time_wait_again_non_tw_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hntw : c.state ≠ .TimeWait) :
    arrive.Conn.time_wait_again bR bM eR eM c flags sequence text = ok c := by
  unfold arrive.Conn.time_wait_again
  apply bind_ok_congr (a := (c.state, false))
  · cases h : c.state <;> simp_all
  · simp only [uncurry_apply_pair]
    obtain ⟨b1, hb1, -⟩ := has_spec flags arrive.FIN
    obtain ⟨b2, hb2, -⟩ := has_spec flags arrive.SYN
    rw [hb1, bind_ok, hb2, bind_ok]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem paws_rejects_fields_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32)) :
    ∃ b : Bool,
      arrive.Conn.paws_rejects_fields bR bM eR eM c flags stamps = ok b ∧
      (b = true ↔
        (flags &&& arrive.RST) = 0#u8 ∧
        c.agreed.stamps = .On ∧
        ∃ v e, stamps = some (v, e) ∧
          seq.lt32 v c.ts_recent = ok true ∧
          c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs) := by
  unfold arrive.Conn.paws_rejects_fields
  obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_spec flags arrive.RST
  rw [hbr, bind_ok]
  cases br with
  | true =>
    simp only [↓reduceIte]
    exact ⟨false, rfl, ⟨(fun h => by cases h), (fun ⟨h0, _⟩ => absurd h0 (hbr_t.mp rfl))⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hr0 : (flags &&& arrive.RST) = 0#u8 := hbr_f.mp rfl
    cases hst : c.agreed.stamps with
    | Off =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact ⟨false, rfl, ⟨(fun h => by cases h), (fun ⟨_, hs, _⟩ => by cases hs)⟩⟩
    | On =>
      simp only [bind_ok, ↓reduceIte]
      cases stamps with
      | none =>
        exact ⟨false, rfl, ⟨(fun h => by cases h), (fun ⟨_, _, v, e, hs, _⟩ => by cases hs)⟩⟩
      | some p =>
        rcases p with ⟨v, e⟩
        obtain ⟨blt, hblt⟩ : ∃ blt : Bool, seq.lt32 v c.ts_recent = ok blt := by
          unfold seq.lt32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
        change ∃ b : Bool,
          (do
            let b2 ← seq.lt32 v c.ts_recent
            if b2 = true then do
              let i ← seq.sub0 c.now c.recv_cold.ts_recent_at
              let i1 ← arrive.TS_IDLE_LIMIT_MS
              ok (decide (i ≤ i1))
            else ok false) = ok b ∧ _
        rw [hblt, bind_ok]
        cases blt with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨false, rfl, ⟨(fun h => by cases h), ?_⟩⟩
          rintro ⟨_, _, v', e', hpeq, hlt', _⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
          rw [hblt] at hlt'; cases ok_inj hlt'
        | true =>
          simp only [↓reduceIte]
          obtain ⟨el, hel, helv⟩ := sub0_spec c.now c.recv_cold.ts_recent_at
          rw [hel, bind_ok]
          have hlim : arrive.TS_IDLE_LIMIT_MS = ok 2073600000#u64 := by
            unfold arrive.TS_IDLE_LIMIT_MS
            obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by scalar_tac))
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := i0) (y := 60#u64) (by scalar_tac))
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.mul_spec (x := i1) (y := 60#u64) (by scalar_tac))
            obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := i2) (y := 1000#u64) (by scalar_tac))
            rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3]
            congr 1; apply UScalar.eq_of_val_eq
            rw [hi3v, hi2v, hi1v, hi0v]
            decide
          rw [hlim, bind_ok]
          refine ⟨decide (el ≤ 2073600000#u64), rfl, ?_⟩
          have hts_eq : TcpProtoSpec.tsIdleLimitMs = 2073600000 := rfl
          constructor
          · intro hle
            have hle_v : el.val ≤ 2073600000 := of_decide_eq_true hle
            exact ⟨hr0, trivial, v, e, rfl, hblt, by rw [hts_eq, ← helv]; exact hle_v⟩
          · rintro ⟨_, _, v', e', hpeq, _, hle_v⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
            exact decide_eq_true (by change el.val ≤ 2073600000; rw [helv, ← hts_eq]; exact hle_v)

theorem paws_rejects_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    ∃ b : Bool,
      arrive.Conn.paws_rejects bR bM eR eM c seg = ok b ∧
      (b = true ↔
        (seg.flags &&& arrive.RST) = 0#u8 ∧
        c.agreed.stamps = .On ∧
        ∃ v e, seg.stamps = some (v, e) ∧
          seq.lt32 v c.ts_recent = ok true ∧
          c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs) :=
  paws_rejects_fields_spec bR bM eR eM c seg.flags seg.stamps

/-! ## `update_window` -/

theorem update_window_scaled_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (position ack window : U64) :
    ∃ (updated : Bool),
      arrive.Conn.update_window_scaled bR bM eR eM c position ack window =
        ok (if updated then { c with send := { c.send with window := window, wl1 := position, wl2 := ack } }
            else c) := by
  let d := core.num.U32.wrapping_sub (UScalar.cast .U32 (position &&& 4294967295#u64))
    (UScalar.cast .U32 (c.send.wl1 &&& 4294967295#u64))
  let newer : Bool :=
    if d = 0#u32 then
      decide (core.num.U32.wrapping_sub (UScalar.cast .U32 (ack &&& 4294967295#u64))
        (UScalar.cast .U32 (c.send.wl2 &&& 4294967295#u64)) < 2147483648#u32)
    else
      decide (core.num.U32.wrapping_sub d 0#u32 < 2147483648#u32)
  refine ⟨newer, ?_⟩
  unfold arrive.Conn.update_window_scaled seq.wire seq.le32
  simp only [lift, bind_ok]
  apply bind_ok_congr (a := newer)
  · dsimp only [newer, d]
    by_cases hd : core.num.U32.wrapping_sub (UScalar.cast .U32 (position &&& 4294967295#u64))
        (UScalar.cast .U32 (c.send.wl1 &&& 4294967295#u64)) = 0#u32
    · simp [hd]
    · simp [hd]
  · split <;> rfl

theorem update_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (position ack : U64) (field : U16)
    (hsh : c.agreed.send_shift.val ≤ 14) :
    ∃ (updated : Bool) (wnd : U64),
      arrive.Conn.update_window bR bM eR eM c position ack field =
        ok (if updated then { c with send := { c.send with window := wnd, wl1 := position, wl2 := ack } }
            else c) ∧
      wnd.val = field.val * 2 ^ c.agreed.send_shift.val ∧
      wnd.val ≤ 1073725440 := by
  unfold arrive.Conn.update_window
  simp only [lift, bind_ok]
  have hsh_lt : c.agreed.send_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  obtain ⟨wnd, hwnd, hwnd_v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec (UScalar.cast .U64 field) c.agreed.send_shift (UScalar.size .U64) hsh_lt rfl)
  rw [hwnd, bind_ok]
  have hcast : (UScalar.cast .U64 field).val = field.val := by
    rw [UScalar.cast_val_eq]
    have hlt : field.val < 2 ^ UScalarTy.U64.numBits := by
      have : field.val ≤ 65535 := by scalar_tac
      have : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
      omega
    exact Nat.mod_eq_of_lt hlt
  have hpow : 2 ^ c.agreed.send_shift.val ≤ 16384 := by
    have h1 : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
    exact h1
  have hfld : field.val ≤ 65535 := by scalar_tac
  have hprod : field.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 :=
    Nat.mul_le_mul hfld hpow
  have hsz : UScalar.size .U64 = 18446744073709551616 := by scalar_tac
  have hwnd_eq : wnd.val = field.val * 2 ^ c.agreed.send_shift.val := by
    rw [hwnd_v, hcast, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨upd, hupd⟩ := update_window_scaled_spec bR bM eR eM c position ack wnd
  exact ⟨upd, wnd, hupd, hwnd_eq, by omega⟩

/-! ## `seq.arm`, `set_ack`, `text_taken_delayed`, `text_taken` -/

theorem seq_arm_spec (base delay : U64) :
    ∃ r : U64, seq.arm base delay = ok r ∧
      r ≠ seq.FAR ∧
      r.val = min (base.val + delay.val) (seq.FAR.val - 1) := by
  unfold seq.arm
  simp only [lift, bind_ok]
  have hfar := far_val
  have hsat := sat_add_u64_val base delay
  by_cases heq : core.num.U64.saturating_add base delay = seq.FAR
  · simp only [heq, ↓reduceIte]
    have hge : (1#u64).val ≤ seq.FAR.val := by rw [hfar]; scalar_tac
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) hge)
    rw [hz]
    have h1 : (1#u64).val = 1 := rfl
    have heq_v : min (base.val + delay.val) U64.max = U64.max := by
      rw [← hsat, heq, hfar]
    refine ⟨z, rfl, (fun h => by have h0 := hzv.1; rw [h, h1] at h0; omega), by rw [hzv.1, h1, hfar]; omega⟩
  · simp only [heq, ↓reduceIte]
    have hne : (core.num.U64.saturating_add base delay).val ≠ U64.max := by
      intro hv; exact heq (UScalar.eq_of_val_eq (by rw [hv, hfar]))
    have hle : (core.num.U64.saturating_add base delay).val ≤ U64.max := by scalar_tac
    refine ⟨core.num.U64.saturating_add base delay, rfl, heq, by rw [hsat, hfar] at *; omega⟩

theorem set_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ w : U64,
      conn.Conn.set_ack bR bM eR eM c at_ =
        ok { c with timers := { c.timers with ack := at_, wake := w } } ∧
      w.val = min c.timers.retransmit.val (min c.timers.persist.val
        (min c.timers.time_wait.val (min at_.val c.timers.idle.val))) := by
  unfold conn.Conn.set_ack
  obtain ⟨w, hw, hw_v⟩ := timers_settle_spec { c.timers with ack := at_ }
  rw [hw, bind_ok]
  exact ⟨w, rfl, hw_v⟩

theorem text_taken_delayed_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (ao : Bool) (ackT w : U64),
      arrive.Conn.text_taken_delayed bR bM eR eM c =
        ok { c with ack_owed := ao, timers := { c.timers with ack := ackT, wake := w } } ∧
      (c.ack_owed = true → ao = true) ∧
      (ao = true ∨ ackT ≠ seq.FAR) ∧
      (c.timers.wake.val = min c.timers.retransmit.val (min c.timers.persist.val
          (min c.timers.time_wait.val (min c.timers.ack.val c.timers.idle.val))) →
        w.val = min c.timers.retransmit.val (min c.timers.persist.val
          (min c.timers.time_wait.val (min ackT.val c.timers.idle.val)))) ∧
      (ackT ≠ c.timers.ack → c.timers.ack = seq.FAR ∧ ackT ≠ seq.FAR ∧
        ackT.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1)) := by
  unfold arrive.Conn.text_taken_delayed
  have hfar := far_val
  have hge : (1#u64).val ≤ seq.FAR.val := by rw [hfar]; scalar_tac
  obtain ⟨f1, hf1, -⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) hge)
  rw [hf1, bind_ok]
  by_cases hnow : c.now >= f1
  · simp only [hnow, ↓reduceIte]
    exact ⟨true, c.timers.ack, c.timers.wake, rfl, fun _ => rfl, Or.inl rfl, id, fun h => absurd rfl h⟩
  · simp only [hnow, ↓reduceIte]
    by_cases hack : c.timers.ack = seq.FAR
    · simp only [hack, ↓reduceIte]
      obtain ⟨at_, hat_, hat_ne, hat_v⟩ := seq_arm_spec c.now c.ack_delay_ms
      rw [hat_, bind_ok]
      obtain ⟨w, hw, hw_v⟩ := set_ack_spec bR bM eR eM c at_
      rw [hw]
      exact ⟨c.ack_owed, at_, w, rfl, id, Or.inr hat_ne, fun _ => hw_v, fun _ => ⟨trivial, hat_ne, hat_v⟩⟩
    · simp only [hack, ↓reduceIte]
      exact ⟨c.ack_owed, c.timers.ack, c.timers.wake, rfl, id, Or.inr hack, id, fun h => absurd rfl h⟩

theorem text_taken_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (ao : Bool) (unack : U8) (ackT w : U64),
      arrive.Conn.text_taken bR bM eR eM c =
        ok { c with
          ack_owed := ao,
          timers := { c.timers with ack := ackT, wake := w },
          recv := { c.recv with unacknowledged := unack } } ∧
      unack.val = min (c.recv.unacknowledged.val + 1) U8.max ∧
      (c.ack_owed = true → ao = true) ∧
      (ao = true ∨ ackT ≠ seq.FAR) ∧
      (c.timers.wake.val = min c.timers.retransmit.val (min c.timers.persist.val
          (min c.timers.time_wait.val (min c.timers.ack.val c.timers.idle.val))) →
        w.val = min c.timers.retransmit.val (min c.timers.persist.val
          (min c.timers.time_wait.val (min ackT.val c.timers.idle.val)))) ∧
      (ackT ≠ c.timers.ack → c.timers.ack = seq.FAR ∧ ackT ≠ seq.FAR ∧
        ackT.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1)) := by
  unfold arrive.Conn.text_taken
  simp only [lift, bind_ok]
  let i := core.num.U8.saturating_add c.recv.unacknowledged 1#u8
  have hi_v : i.val = min (c.recv.unacknowledged.val + 1) U8.max := sat_add_u8_val c.recv.unacknowledged 1#u8
  by_cases himm : ((c.ack_delay_ms = 0#u64) || (i >= 2#u8)) = true
  · dsimp only [i] at himm
    simp only [himm, ↓reduceIte]
    exact ⟨true, i, c.timers.ack, c.timers.wake, rfl, hi_v, fun _ => rfl, Or.inl rfl, id,
      fun h => absurd rfl h⟩
  · dsimp only [i] at himm
    simp only [himm, ↓reduceIte]
    obtain ⟨ao, ackT, w, hd, hao, hdue, hw, hack⟩ :=
      text_taken_delayed_spec bR bM eR eM { c with recv := { c.recv with unacknowledged := i } }
    exact ⟨ao, i, ackT, w, hd, hi_v, hao, hdue, hw, hack⟩

/-! ## `arrive_fin` and `after_ack` on `SynReceived → Established / FinWait1` -/

theorem arrive_fin_syn_recv_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hst : c.state = .Established ∨ c.state = .FinWait1)
    (hrfin : c.recv.fin = false)
    (hsfin : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hrnxt_lt : c.recv.next.val + 1 ≤ UScalar.max .U64)
    (hiss : c.probe_answered = .Yes → c.send.iss.val ≤ c.send.una.val) :
    ∃ (rnxt1 idle1 w ka ut : U64) (m : U8),
      let nextState : conn.State := match c.state with | .FinWait1 => .Closing | _ => .CloseWait
      let c_out : conn.Conn B E :=
        { c with
          state := nextState,
          ack_owed := true,
          changed := true,
          cold_mask := m,
          timers := { c.timers with idle := idle1, wake := w },
          recv := { c.recv with next := rnxt1, fin := true, early := { c.recv.early with len := 0#usize } },
          keep_alive_at := ka,
          user_timeout_at := ut }
      arrive.Conn.arrive_fin bR bM eR eM c = ok c_out ∧
      rnxt1.val = c.recv.next.val + 1 ∧
      (m &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
      ColdMaskSound c_out ∧
      (c.idle = .Off → idle1 = c.timers.idle ∧ w = c.timers.wake ∧ ka = c.keep_alive_at ∧ ut = c.user_timeout_at) ∧
      (c.idle = .On →
        idle1.val = min ka.val ut.val ∧
        w.val = min c.timers.retransmit.val (min c.timers.persist.val
          (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
        ka.val = keepAliveDeadline c_out ∧
        ut.val = userTimeoutDeadline c_out) := by
  unfold arrive.Conn.arrive_fin
  rw [hrfin]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨rnxt1, hrnxt1, hrnxt1_v⟩ := ok_of_spec (UScalar.add_spec (x := c.recv.next) (y := 1#u64) hrnxt_lt)
  rw [hrnxt1, bind_ok]
  unfold assemble.Runs.clear; simp only [bind_ok]
  let pre : conn.Conn B E :=
    { c with recv := { c.recv with next := rnxt1, fin := true, early := { c.recv.early with len := 0#usize } } }
  obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM pre
  have hcms := refresh_cold_mask_sound bR bM eR eM pre m hm
  rw [hm, bind_ok]
  let nextState : conn.State := match c.state with | .FinWait1 => .Closing | _ => .CloseWait
  have hcw_step : ∀ (x : conn.Conn B E),
      x = { pre with cold_mask := m, state := nextState, ack_owed := true, changed := true } →
      ∃ (idle1 w ka ut : U64),
        (do
          let b ← alive.Conn.idle_on bR bM eR eM x
          if b then alive.Conn.arm_idle bR bM eR eM x else ok x) =
          ok { x with timers := { x.timers with idle := idle1, wake := w },
                      keep_alive_at := ka, user_timeout_at := ut } ∧
        (c.idle = .Off → idle1 = c.timers.idle ∧ w = c.timers.wake ∧ ka = c.keep_alive_at ∧ ut = c.user_timeout_at) ∧
        (c.idle = .On →
          idle1.val = min ka.val ut.val ∧
          w.val = min c.timers.retransmit.val (min c.timers.persist.val
            (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
          ka.val = keepAliveDeadline
            { x with timers := { x.timers with idle := idle1, wake := w },
                     keep_alive_at := ka, user_timeout_at := ut } ∧
          ut.val = userTimeoutDeadline
            { x with timers := { x.timers with idle := idle1, wake := w },
                     keep_alive_at := ka, user_timeout_at := ut }) := by
    intro x hx; subst hx
    cases hid : c.idle with
    | Off =>
      unfold alive.Conn.idle_on; dsimp only; rw [bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨c.timers.idle, c.timers.wake, c.keep_alive_at, c.user_timeout_at, rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
    | On =>
      unfold alive.Conn.idle_on; dsimp only; rw [bind_ok]; simp only [↓reduceIte]
      obtain ⟨ka, ut, idle1, w, harm, hmin, hw, -, hka_dl, hut_dl⟩ := arm_idle_spec bR bM eR eM _
      refine ⟨idle1, w, ka, ut, harm, (fun h => by cases h), (fun _ => ⟨hmin, hw, hka_dl, hut_dl hiss⟩)⟩
  obtain ⟨idle1, w, ka, ut, hcw, hoff, hon⟩ := hcw_step _ rfl
  have hcms_out : ColdMaskSound { pre with
      state := nextState, ack_owed := true, changed := true, cold_mask := m,
      timers := { pre.timers with idle := idle1, wake := w },
      keep_alive_at := ka, user_timeout_at := ut } := by
    have htx : coldTx { pre with
        state := nextState, ack_owed := true, changed := true, cold_mask := m,
        timers := { pre.timers with idle := idle1, wake := w },
        keep_alive_at := ka, user_timeout_at := ut } = coldTx { pre with cold_mask := m } := by
      unfold coldTx
      rcases hst with h | h <;> simp only [nextState, pre, h]
    have hrx : coldRx { pre with
        state := nextState, ack_owed := true, changed := true, cold_mask := m,
        timers := { pre.timers with idle := idle1, wake := w },
        keep_alive_at := ka, user_timeout_at := ut } = coldRx { pre with cold_mask := m } := rfl
    exact ⟨fun h => hcms.1 (htx ▸ h), fun h => hcms.2 (hrx ▸ h)⟩
  refine ⟨rnxt1, idle1, w, ka, ut, m, ?_, hrnxt1_v, hcd, hcms_out, hoff, hon⟩
  rcases hst with hst_e | hst_f
  · have hns : nextState = .CloseWait := by simp [nextState, hst_e]
    change (match c.state with | _ => _) = _
    rw [hst_e]; rw [hns] at hcw; exact hcw
  · have hns : nextState = .Closing := by simp [nextState, hst_f]
    change (match c.state with | _ => _) = _
    rw [hst_f]; rw [hns] at hcw
    rcases hsfin with hfn | hfq
    · apply bind_ok_congr (a := (conn.Fin.None, false))
      · change (match c.send.fin with | _ => _) = _; rw [hfn]
      · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have hsf : { pre.send with fin := conn.Fin.None } = pre.send := by
          change { c.send with fin := conn.Fin.None } = c.send; rw [← hfn]
        dsimp only at hsf ⊢
        rw [hsf]; exact hcw
    · apply bind_ok_congr (a := (conn.Fin.Queued, false))
      · change (match c.send.fin with | _ => _) = _; rw [hfq]
      · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have hsf : { pre.send with fin := conn.Fin.Queued } = pre.send := by
          change { c.send with fin := conn.Fin.Queued } = c.send; rw [← hfq]
        dsimp only at hsf ⊢
        rw [hsf]; exact hcw

theorem after_ack_syn_recv_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hsfin : c.send.fin = .None ∨ c.send.fin = .Queued) :
    arrive.Conn.after_ack bR bM eR eM c = ok (arrive.Step.Go, c) := by
  unfold arrive.Conn.after_ack
  rcases hsfin with hfn | hfq
  · apply bind_ok_congr (a := (conn.Fin.None, false))
    · rw [hfn]
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ← hfn]
  · apply bind_ok_congr (a := (conn.Fin.Queued, false))
    · rw [hfq]
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ← hfq]

/-- The advancing SYN-RECEIVED prefix changes only the handshake state, the
window observations and the cold mask before the synchronized ACK continuation.
The supplied equations are the actual scalar operations performed by that
prefix; the cold mask is the one `ack_of_syn` refreshes, which keeps the
deferred bit and is sound. -/
theorem arrive_ack_with_syn_recv_advancing_reduce {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (ack position offered : U64)
    (state : c.state = .SynReceived)
    (ackRead : seq.lift_seq c.send.una seg.ack = ok ack)
    (positionRead : seq.lift_seq c.recv.next seg.seq = ok position)
    (windowRead : (core.convert.num.FromU64U16.from seg.window <<< c.agreed.send_shift) = ok offered)
    (advancing : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val) :
    let maximum := if offered > c.send.max_window then offered else c.send.max_window
    let updated : conn.Conn B E :=
      { c with
        state := match c.send.fin with | .None => .Established | _ => .FinWait1
        changed := true
        send := { c.send with window := offered, max_window := maximum, wl1 := position, wl2 := ack } }
    ∃ mask : U8,
      (mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { updated with cold_mask := mask } ∧
      arrive.Conn.arrive_ack_with bR bM eR eM c seg sack sackLen =
        arrive.Conn.arrive_ack_with bR bM eR eM { updated with cold_mask := mask } seg sack sackLen := by
  intro maximum updated
  obtain ⟨oldLow, oldLowRead, oldLowValue⟩ := sub0_spec c.send.una c.send.max_window
  obtain ⟨newLow, newLowRead, newLowValue⟩ := sub0_spec c.send.una maximum
  have oldRange : ((ack < oldLow) || (ack > c.send.max)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  have newRange : ((ack < newLow) || (ack > c.send.max)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  have bounded : offered.val ≤ maximum.val := by
    dsimp only [maximum]
    split <;> scalar_tac
  have notLarger : ¬ offered > maximum := by scalar_tac
  obtain ⟨mw, mask, hmw, refreshed, keeps, sound, run⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_syn_recv_accept_spec bR bM eR eM c seg sack
      sackLen ack oldLow offered position ackRead oldLowRead oldRange state advancing positionRead
      windowRead
  subst hmw
  refine ⟨mask, keeps, sound, ?_⟩
  have notSynRecv : ({ updated with cold_mask := mask } : conn.Conn B E).state ≠ .SynReceived := by
    show (match c.send.fin with | .None => conn.State.Established | _ => .FinWait1) ≠ _
    cases c.send.fin <;> intro h <;> cases h
  obtain ⟨keep, take⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec bR bM eR eM
      { updated with cold_mask := mask } seg sack sackLen ack newLow ackRead newLowRead newRange
      notSynRecv
  by_cases synUnacked : c.send.una = c.send.iss
  · obtain ⟨mask', refreshed', -, -, run'⟩ :=
      take ⟨synUnacked, advancing⟩ offered position positionRead windowRead
    have again := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_again_spec bR bM eR eM
      updated mask refreshed
    simp only [updated, notLarger, ↓reduceIte] at refreshed' run'
    have e := Result.ok_injective (refreshed'.symm.trans again)
    exact run.trans (run'.trans
      (congrArg (fun x => arrive.Conn.accept_ack bR bM eR eM x seg sack sackLen ack) e)).symm
  · exact run.trans (keep (fun h => synUnacked h.1)).symm

#print axioms arrive_ack_with_syn_recv_advancing_reduce

/-- A successful SYN-RECEIVED ACK must advance UNA: an unacceptable ACK drops,
and an in-range nonadvancing ACK returns a reset before the continuation. -/
theorem arrive_ack_with_syn_recv_go_advances {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c final : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (ack : U64) (state : c.state = .SynReceived)
    (ackRead : seq.lift_seq c.send.una seg.ack = ok ack)
    (called : arrive.Conn.arrive_ack_with bR bM eR eM c seg sack sackLen = ok (.Go, final)) :
    c.send.una.val < ack.val := by
  by_contra notAdvancing
  have stopped : ack ≤ c.send.una := by
    have : ¬ (c.send.una.val < ack.val) := notAdvancing
    show ack.val ≤ c.send.una.val
    omega
  obtain ⟨low, lowRead, lowValue⟩ := sub0_spec c.send.una c.send.max_window
  unfold arrive.Conn.arrive_ack_with at called
  rw [ackRead, bind_ok, lowRead, bind_ok] at called
  split at called
  · have impossible := (Prod.mk.inj (ok_inj called)).1
    cases impossible
  · simp only [state, bind_ok, uncurry_apply_pair, stopped, decide_true, Bool.and_self,
      Bool.true_and, ↓reduceIte] at called
    have impossible := (Prod.mk.inj (ok_inj called)).1
    cases impossible

#print axioms arrive_ack_with_syn_recv_go_advances

end TcpLayerTopHandshakeSynRecvSpecs
