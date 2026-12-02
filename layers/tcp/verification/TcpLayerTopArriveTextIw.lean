import TcpLayerTopArriveTextGate

/-! # The `COLD_IW` bit across the receive side of an arrival (`TcpLayerTopArriveTextIw`)

The twin of `TcpLayerTopArriveTextGate` for the `COLD_IW` bit. `refresh_cold_mask` keeps it and
`listen_again` keeps it; `close_row` clears it (`COLD_DEFERRED | COLD_IW`), but its row is
CLOSED, which has no four-tuple, so the statements here hold of rows with a four-tuple.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopAckStageGate TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopArriveTextIw

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- The `COLD_IW` bit of a row. -/
abbrev iwBit {B E : Type} (c : conn.Conn B E) : Nat := c.incarnation.cold_mask.val &&& conn.COLD_IW.val

section Steps
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem refresh_gate_iw (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ∃ m : U8, d = { x with incarnation.cold_mask := m } ∧ iwBit d = iwBit x := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x m h
  refine ⟨m, rfl, ?_⟩
  have kv := congrArg UScalar.val kept
  rw [UScalar.val_and, UScalar.val_and] at kv
  have eight : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_IW.val = conn.COLD_IW.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
  change m.val &&& conn.COLD_IW.val = x.incarnation.cold_mask.val &&& conn.COLD_IW.val
  rw [← eight, ← Nat.and_assoc, ← Nat.and_assoc, kv]

/-- The `COLD_IW` bit and the send buffer kept, and no step into SYN-RECEIVED. -/
structure IwKeep (x d : conn.Conn B E) : Prop where
  bit : iwBit d = iwBit x
  syn : d.incarnation.state = .SynReceived → x.incarnation.state = .SynReceived
  buf : d.send_buffer = x.send_buffer

theorem IwKeep.refl (x : conn.Conn B E) : IwKeep x x := ⟨rfl, id, rfl⟩

theorem IwKeep.trans {x y z : conn.Conn B E} (h1 : IwKeep x y) (h2 : IwKeep y z) :
    IwKeep x z := ⟨h2.1.trans h1.1, fun s => h1.2 (h2.2 s), h2.3.trans h1.3⟩

/-- A step from a row with the bit, the send buffer and the state of `x`. -/
theorem IwKeep.mid {x y z : conn.Conn B E} (h2 : IwKeep y z) (hb : iwBit y = iwBit x)
    (hs : y.incarnation.state = .SynReceived → x.incarnation.state = .SynReceived)
    (hbuf : y.send_buffer = x.send_buffer := by rfl) :
    IwKeep x z := ⟨h2.1.trans hb, fun s => hs (h2.2 s), h2.3.trans hbuf⟩

theorem IwKeep.of_refresh {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : IwKeep x d := by
  obtain ⟨m, rfl, bit⟩ := refresh_gate_iw iR iM eR eM x d h
  exact ⟨bit, id, rfl⟩

theorem arm_idle_iw (c c' : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    IwKeep c c' := by
  obtain ⟨-, st, -⟩ := TcpLayerArrive.arm_idle_frame iR iM eR eM c c' h
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  refine ⟨?_, fun s => by rw [← st]; exact s, ?_⟩ <;> rw [← ok_inj h]

theorem note_urgent_iw (c c' : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') : IwKeep c c' := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      exact IwKeep.mid (IwKeep.of_refresh iR iM eR eM h) rfl id
    · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩

theorem write_uncovered_iw (c c' : conn.Conn B E) (pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') : IwKeep c c' := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩

theorem record_sack_recent_iw (c c' : conn.Conn B E) (s e : U64)
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') : IwKeep c c' := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩

theorem evict_highest_run_iw (c c' : conn.Conn B E)
    (h : arrive.Conn.evict_highest_run iR iM eR eM c = ok c') : IwKeep c c' := by
  unfold arrive.Conn.evict_highest_run at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> rw [← ok_inj h] <;> exact ⟨rfl, id, rfl⟩

theorem hold_early_iw (c c' : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (pos : U64)
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') : IwKeep c c' := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_iw iR iM eR eM _ c1 _ _ hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        refine IwKeep.trans (IwKeep.mid h1 rfl id) ?_
        exact IwKeep.mid (IwKeep.of_refresh iR iM eR eM h) rfl id
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_iw iR iM eR eM _ c1 _ _ hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨inserted, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases inserted with
      | none =>
        dsimp only at h
        obtain ⟨snapshot, snapshotRun, h⟩ := bind_ok_inv h
        obtain ⟨c2, evict, snapshotRun⟩ := bind_ok_inv snapshotRun
        have h2 := evict_highest_run_iw iR iM eR eM _ c2 evict
        obtain ⟨⟨added, _⟩, -, snapshotRun⟩ := bind_ok_inv snapshotRun
        simp only [uncurry_apply_pair] at snapshotRun
        rw [← ok_inj snapshotRun] at h
        have h12 : IwKeep c c2 := IwKeep.trans (IwKeep.mid h1 rfl id) (IwKeep.mid h2 rfl id)
        cases added with
        | none => rw [← ok_inj h]; exact IwKeep.trans h12 ⟨rfl, id, rfl⟩
        | some idx =>
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
          have h3 := record_sack_recent_iw iR iM eR eM _ c3 _ _ hc3
          refine IwKeep.trans (IwKeep.trans h12 (IwKeep.mid h3 rfl id)) ?_
          exact IwKeep.mid (IwKeep.of_refresh iR iM eR eM h) rfl id
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_iw iR iM eR eM _ c2 _ _ hc2
        refine IwKeep.trans (IwKeep.trans (IwKeep.mid h1 rfl id) (IwKeep.mid h2 rfl id)) ?_
        exact IwKeep.mid (IwKeep.of_refresh iR iM eR eM h) rfl id

theorem enter_time_wait_iw (x y : conn.Conn B E) (t : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM x t = ok y) : IwKeep x y := by
  unfold conn.Conn.enter_time_wait at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, (fun e => by cases e), rfl⟩

theorem arrive_fin_iw (c c' : conn.Conn B E)
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') : IwKeep c c' := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
    have hs : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> rw [hx] at hsb <;>
        exact (Prod.mk.inj (ok_inj hsb)).1.symm
    subst hs
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := enter_time_wait_iw iR iM eR eM _ c1 _ hc1
      rw [← ok_inj h]
      exact IwKeep.mid (IwKeep.trans h1 ⟨rfl, fun e => e, rfl⟩) rfl id
    · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 : IwKeep c c1 := IwKeep.mid (IwKeep.of_refresh iR iM eR eM hc1) rfl id
    obtain ⟨m, hm, -⟩ := refresh_gate_iw iR iM eR eM _ c1 hc1
    subst hm
    cases hst : c.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact IwKeep.trans h1 ⟨rfl, (fun e => by cases e), rfl⟩)
      | (have h2 := enter_time_wait_iw iR iM eR eM _ c' _ h
         exact IwKeep.trans h1 (IwKeep.mid h2 rfl (fun e => by cases e)))
      | (obtain ⟨_, -, h⟩ := bind_ok_inv h
         split at h
         · have h2 := arm_idle_iw iR iM eR eM _ c' h
           exact IwKeep.trans h1 (IwKeep.mid h2 rfl (fun e => by cases e))
         · rw [← ok_inj h]; exact IwKeep.trans h1 ⟨rfl, (fun e => by cases e), rfl⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · have h2 := enter_time_wait_iw iR iM eR eM _ c' _ h
           exact IwKeep.trans h1 (IwKeep.mid h2 rfl (fun e => by cases e))
         · obtain ⟨_, -, h⟩ := bind_ok_inv h
           split at h
           · have h2 := arm_idle_iw iR iM eR eM _ c' h
             exact IwKeep.trans h1 (IwKeep.mid h2 rfl (fun e => by cases e))
           · rw [← ok_inj h]; exact IwKeep.trans h1 ⟨rfl, (fun e => by cases e), rfl⟩)

theorem join_early_held_iw (c c' : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') : IwKeep c c' := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have e1 : IwKeep c c1 := by
    split at hc1
    · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      simp only [lift, bind_ok] at hc1
      obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      exact IwKeep.mid (IwKeep.of_refresh iR iM eR eM hc1) rfl id
    · rw [← ok_inj hc1]; exact ⟨rfl, id, rfl⟩
  split at h
  · exact e1.trans (arrive_fin_iw iR iM eR eM c1 c' h)
  · rw [← ok_inj h]; exact e1

theorem text_taken_iw (c c' : conn.Conn B E)
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') : IwKeep c c' := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
      · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩

theorem take_text_iw (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (w : Bool) (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    IwKeep c c' := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_iw iR iM eR eM c c1 _ _ _ _ hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact h1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ⟨rfl, id, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : IwKeep c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair, lift, bind_ok] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨rfl, id, rfl⟩
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_iw iR iM eR eM c c2 _ _ hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : IwKeep c2 c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact ⟨rfl, id, rfl⟩
            · exact IwKeep.mid (join_early_held_iw iR iM eR eM _ c3 hc3) rfl id
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact IwKeep.trans h2 (IwKeep.mid (IwKeep.trans h3 ⟨rfl, id, rfl⟩) rfl id)
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_iw iR iM eR eM _ c2 hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact IwKeep.trans h1 (IwKeep.mid h2 rfl id)

theorem listen_again_iw (x d : conn.Conn B E)
    (h : arrive.Conn.listen_again iR iM eR eM x = ok d) : d.incarnation.state = .Listen := by
  unfold arrive.Conn.listen_again at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h]

theorem close_row_iw (x d : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM x = ok d) : d.incarnation.state = .Closed := by
  unfold arrive.Conn.close_row at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

/-- `arrive_text` keeps the `COLD_IW` bit of a row that is not SYN-RECEIVED and keeps its
four-tuple, and its send buffer. -/
theorem arrive_text_iw_buf (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hns : c.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    HasFourTuple c'.incarnation.state → iwBit c' = iwBit c ∧ c'.send_buffer = c.send_buffer := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨st0, tt⟩, hst0, h⟩ := bind_ok_inv h
  have hs0 : st0 = c.incarnation.state := by
    cases hx : c.incarnation.state <;> rw [hx] at hst0 <;>
      exact (Prod.mk.inj (ok_inj hst0)).1.symm
  subst hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : IwKeep c c1 := by
    split at hc1
    · exact IwKeep.mid (note_urgent_iw iR iM eR eM _ c1 _ _ hc1) rfl id
    · rw [← ok_inj hc1]; exact ⟨rfl, id, rfl⟩
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : IwKeep c1 c2 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_iw iR iM eR eM c1 c3 _ _ _ _ hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id, rfl⟩
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : IwKeep c2 c3 := by
    split at hc3
    · split at hc3
      · exact arrive_fin_iw iR iM eR eM c2 c3 hc3
      · rw [← ok_inj hc3]; exact ⟨rfl, id, rfl⟩
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with e | ⟨tbl, n, e, -⟩ |
          ⟨n, mask, run, -, -⟩
        · rw [e]; exact ⟨rfl, id, rfl⟩
        · rw [e]; exact ⟨rfl, id, rfl⟩
        · exact IwKeep.mid (IwKeep.of_refresh iR iM eR eM run) rfl id
      · rw [← ok_inj hc3]; exact ⟨rfl, id, rfl⟩
  have h13 : IwKeep c c3 := h1.trans (h2.trans h3)
  have ns3 : c3.incarnation.state ≠ .SynReceived := fun e => hns (h13.2 e)
  split at h
  · unfold arrive.Conn.reset at h
    obtain ⟨⟨s0, b0⟩, hsb, h⟩ := bind_ok_inv h
    have hb : b0 = false := by
      cases hx : c3.incarnation.state <;> rw [hx] at hsb <;>
        first
        | exact absurd hx ns3
        | exact (Prod.mk.inj (ok_inj hsb)).2.symm
    subst hb
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b2, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨o, b3⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
    obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
    have k1 : ¬ HasFourTuple self1.incarnation.state := by
      split at hs1
      · simp only [lift, bind_ok] at hs1
        obtain ⟨la, hla, hs1⟩ := bind_ok_inv hs1
        have e := listen_again_iw iR iM eR eM _ la hla
        split at hs1
        · rw [← ok_inj hs1]; show ¬ HasFourTuple la.incarnation.state; rw [e]; exact id
        · rw [← ok_inj hs1]; show ¬ HasFourTuple la.incarnation.state; rw [e]; exact id
      · obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨cl, hcl, hs1⟩ := bind_ok_inv hs1
        have e := close_row_iw iR iM eR eM _ cl hcl
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        rw [← ok_inj hs1]; show ¬ HasFourTuple cl.incarnation.state; rw [e]; exact id
    obtain ⟨m, rfl, bit⟩ := refresh_gate_iw iR iM eR eM self1 self2 hs2
    rw [← ok_inj h]
    exact fun f => absurd f k1
  · rw [← ok_inj h]; exact fun _ => ⟨h13.1, h13.3⟩

theorem arrive_text_iw (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hns : c.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    HasFourTuple c'.incarnation.state → iwBit c' = iwBit c := fun f =>
  (arrive_text_iw_buf iR iM eR eM c c' seg bytes hns h f).1

theorem heard_iw (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') : IwKeep c c' := by
  unfold alive.Conn.heard at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · exact IwKeep.mid (arm_idle_iw iR iM eR eM _ c' h) rfl id
  · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩

theorem note_timestamp_iw (c c' : conn.Conn B E) (seg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM c seg = ok c') : IwKeep c c' := by
  unfold arrive.Conn.note_timestamp at h
  cases hst : seg.stamps with
  | none => rw [hst] at h; rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
  | some p =>
    rw [hst] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, id, rfl⟩

/-- The receive side before the text (`heard`, the timestamp, the ECN echo): the bit kept. -/
theorem pre_text_iw {c2 c3 c4 c5 : conn.Conn B E} {sg : arrive.Seg} {ce isAcc : Bool}
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
          ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) :
    IwKeep c2 c5 := by
  have h3 := heard_iw iR iM eR eM c2 c3 _ hc3
  have h4 : IwKeep c3 c4 := by
    by_cases hi : isAcc = true
    · cases hs : c3.agreed.stamps
      · rw [hc4b (fun _ => hs)]; exact ⟨rfl, id, rfl⟩
      · exact note_timestamp_iw iR iM eR eM c3 c4 sg (hc4a hi hs)
    · rw [hc4b (fun e => absurd e hi)]; exact ⟨rfl, id, rfl⟩
  have h5 : IwKeep c4 c5 := by
    by_cases hi : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · exact IwKeep.mid (IwKeep.of_refresh iR iM eR eM (hc5a hi.1 hi.2.1 hi.2.2)) rfl id
    · rw [hc5b (fun a b => by
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨a, b, he⟩ hi)]
      exact ⟨rfl, id, rfl⟩
  exact h3.trans (h4.trans h5)

/-- The whole tail after the ACK stage: the `COLD_IW` bit kept on a row with a four-tuple. -/
theorem go_tail_iw (c c' c2 : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hns : c2.incarnation.state ≠ .SynReceived) :
    HasFourTuple c'.incarnation.state → iwBit c' = iwBit c2 := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, -, -, -, h3, h4a, h4b, h5a, h5b, h6, open_, closed⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape_full iR iM eR eM c sg bytes sack sack_len ce reply
      c' c2 h hr hm hpass hsyn hya hgo
  have k5 := pre_text_iw iR iM eR eM h3 h4a h4b h5a h5b
  have b6 := arrive_text_iw iR iM eR eM c5 c6 sg bytes (fun e => hns (k5.2 e)) h6
  intro f
  by_cases cl : c6.state = .Closed
  · rw [(closed cl).2] at f
    change HasFourTuple c6.incarnation.state at f
    rw [show c6.incarnation.state = .Closed from cl] at f
    exact f.elim
  · have e := (open_ cl).2.1
    have f6 : HasFourTuple c6.incarnation.state := by rw [e] at f; exact f
    rw [e]
    exact (b6 f6).trans k5.1

end Steps

end TcpLayerTopArriveTextIw
