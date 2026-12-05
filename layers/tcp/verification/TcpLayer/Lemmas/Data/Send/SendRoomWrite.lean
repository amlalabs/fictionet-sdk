import FictionetLayerTcp
import RfcFormTcpInPlace
import TcpLayer.Lemmas.Data.Ring.FreeRunsWriteSpec
import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Lemmas.Scoreboard

/-! # A caller's write in the send room (`Tcp::send_room`)

A caller of the in-place SEND asks `Tcp::send_room` for the free room of the
named connection's send ring and writes its octets at the start of it, the
first run then the second (`HostCalls.inPlaceCall`). `roomWritten` is the host
after that write.

* `free_runs_write_ring`: on the ring, the write keeps the start, the count,
  the storage's length and the octets held; counted, the octets written follow
  the octets held.
* `named_mut_spec`: `Tcp::named_mut` hands out the row of a live name (a row of
  the name's generation, not CLOSED) and hands it back into the same slot.
* `send_room_write_spec`: the host after the write is `s` with rows that hold
  the rows of `s` up to `SendHeld` (`RowsHeld`), and on a live named row with
  room for the octets, counting them makes the ring hold the octets it held
  then the octets written.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopFrameSendHeld
open TcpProtoSpec.HostCalls (writtenOver)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataSendRoom

open TcpLayerAcceptable (ok_of_spec)
open TcpLayerScoreboard (ok_inj)

theorem ringSlice_take (s : List U8) (start n m : Nat) (h : n ≤ m) :
    (ringSlice s start m).take n = ringSlice s start n := by
  unfold ringSlice
  split
  · simp
  · rw [← List.map_take, List.take_range, Nat.min_eq_left h]

/-- The ring after a caller wrote `d` at the start of its free room: the same start,
count and storage length, the same octets held, and with the `d.length` octets
written counted (when they fit) the octets held then `d`. -/
theorem free_runs_write_ring {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (d : Slice U8) (hwf : RingWf lw r) :
    ∃ o back, ring.Ring.free_runs_mut bR bM r = ok (o, back) ∧
      ∃ r', (match o with
        | none => back none
        | some (a, b) => back (some (writtenOver a d.val, writtenOver b (d.val.drop a.length)))) = r' ∧
      r' = { r with storage := r'.storage } ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      ringBytes lw r' = ringBytes lw r ∧
      (∀ k, k < r.len.val → ringByteAt lw r' k = ringByteAt lw r k) ∧
      (d.val.length ≤ (lw.view r.storage).length - r.len.val → ∀ lnew : Usize,
        lnew.val = r.len.val + d.val.length →
        ringBytes lw { r' with len := lnew } = ringBytes lw r ++ d.val) := by
  obtain ⟨o, back, hfr, hnone, hsome⟩ := free_runs_write_spec lw r d.val hwf
  refine ⟨o, back, hfr, ?_⟩
  rcases o with _ | ⟨a, b⟩
  · obtain ⟨hz, hb⟩ := hnone rfl
    refine ⟨r, hb, rfl, rfl, rfl, fun _ _ => rfl, fun hd lnew hl => ?_⟩
    have hd0 : d.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hl0 : lnew = r.len := UScalar.eq_of_val_eq (by omega)
    subst hl0
    rw [hd0, List.append_nil]
  · have hs := hsome a b rfl
    dsimp only at hs
    obtain ⟨heq, hpos, hlen', hget⟩ := hs
    refine ⟨back (some (writtenOver a d.val, writtenOver b (d.val.drop a.val.length))), rfl, ?_⟩
    generalize back (some (writtenOver a d.val, writtenOver b (d.val.drop a.val.length))) = R'
      at heq hlen' hget ⊢
    generalize R'.storage = t at heq hlen' hget
    subst heq
    obtain ⟨hcap, hlen, hst, -⟩ := hwf
    have hcapne : (lw.view r.storage).length ≠ 0 := by omega
    have hdl : d.length = d.val.length := rfl
    obtain ⟨cntU, hcntv⟩ : ∃ c : Usize,
        c.val = min d.val.length ((lw.view r.storage).length - r.len.val) := by
      obtain ⟨rm, -, hrmv, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := Slice.len (lw.view r.storage)) (y := r.len)
          (by rw [Slice.len_val]; exact hlen))
      rw [Slice.len_val] at hrmv
      by_cases hle : d.val.length ≤ (lw.view r.storage).length - r.len.val
      · exact ⟨Slice.len d, by rw [Slice.len_val]; omega⟩
      · exact ⟨rm, by omega⟩
    obtain ⟨lnew0, -, hlnew0⟩ := ok_of_spec
      (UScalar.add_spec (x := r.len) (y := cntU) (by rw [usize_max_eq]; omega))
    obtain ⟨-, rb', -⟩ := ring_write_post lw r d t cntU lnew0
      ((r.start.val + r.len.val) % (lw.view r.storage).length)
      (min cntU.val ((lw.view r.storage).length -
        (r.start.val + r.len.val) % (lw.view r.storage).length))
      ⟨hcap, hlen, hst, fun h => absurd h hcapne⟩ hpos (by omega) (by omega) hlnew0 rfl
      (Nat.mod_lt _ hpos) rfl hlen' (fun p hp => by rw [hcntv]; exact hget p hp)
    have hrb_len : (ringBytes lw r).length = r.len.val := ringSlice_length _ _ _ hpos
    have hRB : ringBytes lw { r with storage := t } = ringBytes lw r := by
      have h1 : ringBytes lw { r with storage := t } =
          (ringBytes lw { r with storage := t, len := lnew0 }).take r.len.val := by
        show ringSlice _ _ _ = (ringSlice _ _ _).take _
        rw [ringSlice_take _ _ _ _ (by show r.len.val ≤ lnew0.val; omega)]
      rw [h1, rb', List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    refine ⟨rfl, hlen', hRB, fun k hk => ?_, fun hd lnew hl => ?_⟩
    · have hk' := congrArg (fun L => L[k]?) hRB
      have hpos' : 0 < (lw.view t).length := by omega
      have hl2 : (lw.view t).val.length = (lw.view r.storage).val.length := hlen'
      simp only [ringBytes] at hk'
      rw [ringSlice_getElem? hpos' hk, ringSlice_getElem? hpos hk, hl2] at hk'
      have hc1 : ¬ (lw.view r.storage).val.length = 0 := hcapne
      show (if (lw.view t).val.length = 0 then 0 else
          UInt8.ofNat ((lw.view t).val.getD ((r.start.val + k) % (lw.view t).val.length) 0#u8).val) =
        (if (lw.view r.storage).val.length = 0 then 0 else
          UInt8.ofNat ((lw.view r.storage).val.getD
            ((r.start.val + k) % (lw.view r.storage).val.length) 0#u8).val)
      rw [hl2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hk']
    · have hle : cntU.val = d.val.length := by omega
      have hl0 : lnew = lnew0 := UScalar.eq_of_val_eq (by omega)
      subst hl0
      show ringBytes lw { r with storage := t, len := lnew } = _
      rw [rb', hle, List.take_of_length_le (Nat.le_refl _)]

/-- The host after a caller of the in-place SEND wrote `d` at the start of the send
room `room` that `back` hands back (`HostCalls.inPlaceCall`). -/
def roomWritten {M Bf Rn Rw Ow : Type}
    (back : Option ((Slice U8) × (Slice U8)) → Tcp M Bf Rn Rw Ow)
    (room : Option ((Slice U8) × (Slice U8))) (d : Slice U8) : Tcp M Bf Rn Rw Ow :=
  match room with
  | none => back none
  | some (a, b) => back (some (writtenOver a d.val, writtenOver b (d.val.drop a.length)))

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp::named_mut`: it hands out the row of a live name and hands any row back into
the name's slot; with no live row it hands the rows back as they were. -/
theorem named_mut_spec (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ o back, stream.Tcp.named_mut mem s nm = ok (o, back) ∧
      (o = none → ∀ x, ∃ rows', back x = { s with rows := rows' } ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
        ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      (∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) →
        r.state ≠ .Closed → r.generation = nm.generation → o = some r) ∧
      (∀ r, o = some r →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) ∧
        ∀ c, ∃ rows', back (some c) = { s with rows := rows' } ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
          ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' j =
            if j = nm.row then ok (some c) else
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  obtain ⟨o, rback, hrow, hmut⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have hid := laws.rows.2.2.2 s.rows nm.row rback hmut
    obtain ⟨back, hres, hbk⟩ : ∃ back, stream.Tcp.named_mut mem s nm = ok (none, back) ∧
        ∀ x, back x = { s with rows := rback none } := by
      unfold stream.Tcp.named_mut
      simp only [hmut, bind_ok, uncurry_apply_pair]
      refine ⟨_, rfl, fun _ => ?_⟩
      rfl
    exact ⟨none, back, hres, fun _ x => ⟨rback none, hbk x, by rw [hid], fun j => by rw [hid]⟩,
      fun r hr => (by rw [hrow] at hr; cases ok_inj hr), fun r h => (by cases h)⟩
  | some row =>
    have hl := laws.rows.2.1 s.rows nm.row row rback hmut
    have hsame : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (rback (some row)) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
      intro j
      rw [(hl row).2 j]
      split
      · next h => rw [h, hrow]
      · rfl
    have hrow' : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) →
        r = row := fun r hr => by rw [hrow] at hr; exact (Option.some.inj (ok_inj hr)).symm
    by_cases hlive : row.incarnation.state ≠ .Closed ∧ row.generation = nm.generation
    · obtain ⟨hcl, hg⟩ := hlive
      have hb : (row.generation != nm.generation) = false := by simp [hg]
      obtain ⟨back, hres, hbk⟩ : ∃ back, stream.Tcp.named_mut mem s nm = ok (some row, back) ∧
          ∀ c, back (some c) = { s with rows := rback (some c) } := by
        unfold stream.Tcp.named_mut
        simp only [hmut, bind_ok, uncurry_apply_pair]
        cases hst : row.incarnation.state
        case Closed => exact absurd hst hcl
        all_goals
          simp only [bind_ok, hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, fun _ => ?_⟩
          rfl
      exact ⟨some row, back, hres, fun h => (by cases h),
        fun r hr _ _ => (by obtain rfl := hrow' r hr; rfl),
        fun r h => (by cases h; exact ⟨hrow, fun c => ⟨rback (some c), hbk c, (hl c).1, (hl c).2⟩⟩)⟩
    · obtain ⟨back, hres, hbk⟩ : ∃ back, stream.Tcp.named_mut mem s nm = ok (none, back) ∧
          ∀ x, back x = { s with rows := rback (some row) } := by
        unfold stream.Tcp.named_mut
        by_cases hcl : row.incarnation.state = .Closed
        · simp only [hmut, bind_ok, uncurry_apply_pair, hcl, Bool.true_or, ↓reduceIte]
          refine ⟨_, rfl, fun _ => ?_⟩
          rfl
        · have hg : row.generation ≠ nm.generation := fun hg => hlive ⟨hcl, hg⟩
          have hb : (row.generation != nm.generation) = true := by simp [hg]
          simp only [hmut, bind_ok, uncurry_apply_pair]
          cases hst : row.incarnation.state
          case Closed => exact absurd hst hcl
          all_goals
            simp only [bind_ok, hb, Bool.or_true, ↓reduceIte]
            refine ⟨_, rfl, fun _ => ?_⟩
            rfl
      exact ⟨none, back, hres, fun _ x => ⟨rback (some row), hbk x, (hl row).1, hsame⟩,
        fun r hr hcl hg => (by obtain rfl := hrow' r hr; exact absurd ⟨hcl, hg⟩ hlive),
        fun r h => (by cases h)⟩

/-- The host after a caller wrote `d` in the send room of `nm`: `s` with rows that hold
the rows of `s` up to `SendHeld`; and on a live named row with room for `d`, counting
the octets written makes the send ring hold the octets it held then `d`. -/
theorem send_room_write_spec (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (nm : fictionet_interface_streams.tcp.TcpName) (d : Slice U8)
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer) :
    ∃ room back, stream.Tcp.send_room mem s nm = ok (room, back) ∧
      ∃ rows₁, roomWritten back room d = { s with rows := rows₁ } ∧
        RowsHeld mem laws s rows₁ ∧
        ∀ r₁, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows₁ nm.row = ok (some r₁) →
          r₁.state ≠ .Closed → r₁.generation = nm.generation →
          d.val.length ≤ ((bufLaw laws).view r₁.send_buffer.storage).length -
            r₁.send_buffer.len.val →
          ∀ lnew : Usize, lnew.val = r₁.send_buffer.len.val + d.val.length →
            ringBytes (bufLaw laws) { r₁.send_buffer with len := lnew } =
              ringBytes (bufLaw laws) r₁.send_buffer ++ d.val := by
  obtain ⟨o, nback, hnm, hnone, hlive, hsome⟩ := named_mut_spec mem laws s nm
  cases o with
  | none =>
    obtain ⟨back, hres, hbk⟩ : ∃ back, stream.Tcp.send_room mem s nm = ok (none, back) ∧
        back none = nback none := by
      unfold stream.Tcp.send_room
      simp only [hnm, bind_ok, uncurry_apply_pair]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨rows', hb, hc, hr⟩ := hnone rfl none
    refine ⟨none, back, hres, rows', hbk.trans hb,
      ⟨hc, fun i r₁ h => ⟨r₁, by rw [← hr i]; exact h, SendHeld.refl r₁⟩,
        fun i r h => ⟨r, by rw [hr i]; exact h, SendHeld.refl r⟩⟩, ?_⟩
    intro r₁ h1 hcl hg
    rw [hr] at h1
    cases hlive r₁ h1 hcl hg
  | some row =>
    obtain ⟨hrow, hset⟩ := hsome row rfl
    obtain ⟨o1, fback, hfr, R', hR', heq, hlen', hRB, hbyte, hwrit⟩ :=
      free_runs_write_ring (bufLaw laws) row.send_buffer d (hwf row hrow)
    obtain ⟨back, hres, hbk⟩ : ∃ back, stream.Tcp.send_room mem s nm = ok (o1, back) ∧
        ∀ o2, back o2 = nback (some { row with send_buffer := fback o2 }) := by
      unfold stream.Tcp.send_room
      simp only [hnm, bind_ok, uncurry_apply_pair, hfr]
      refine ⟨_, rfl, fun _ => ?_⟩
      rfl
    obtain ⟨rows', hb, hc, hr⟩ := hset { row with send_buffer := R' }
    have hrw : roomWritten back o1 d = nback (some { row with send_buffer := R' }) := by
      rw [← hR']; rcases o1 with _ | ⟨a, b⟩ <;> exact hbk _
    have hheld : SendHeld (bufLaw laws) row { row with send_buffer := R' } :=
      ⟨R'.storage, by rw [heq], hlen', hbyte⟩
    have hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' nm.row =
        ok (some { row with send_buffer := R' }) := by rw [hr nm.row]; simp
    refine ⟨o1, back, hres, rows', hrw.trans hb, ⟨hc, fun i r₁ h => ?_, fun i r h => ?_⟩, ?_⟩
    · by_cases hi : i = nm.row
      · subst hi
        rw [hat] at h
        obtain rfl := Option.some.inj (ok_inj h)
        exact ⟨row, hrow, hheld⟩
      · simp only [hr i, hi, ↓reduceIte] at h
        exact ⟨r₁, h, SendHeld.refl r₁⟩
    · by_cases hi : i = nm.row
      · subst hi
        rw [hrow] at h
        obtain rfl := Option.some.inj (ok_inj h)
        exact ⟨_, hat, hheld⟩
      · exact ⟨r, by simp only [hr i, hi, ↓reduceIte]; exact h, SendHeld.refl r⟩
    · intro r₁ h1 _ _ hd lnew hl
      rw [hat] at h1
      obtain rfl := Option.some.inj (ok_inj h1)
      have hRlen : R'.len = row.send_buffer.len := by rw [heq]
      have hd' : d.val.length ≤ ((bufLaw laws).view R'.storage).length - R'.len.val := hd
      have hl' : lnew.val = R'.len.val + d.val.length := hl
      rw [hlen', hRlen] at hd'
      rw [hRlen] at hl'
      show ringBytes (bufLaw laws) { R' with len := lnew } = ringBytes (bufLaw laws) R' ++ d.val
      rw [hwrit hd' lnew hl', hRB]

end TcpLayerTopDataSendRoom
