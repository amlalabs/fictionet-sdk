/-
Ring-buffer and receive-consume equivalence lemmas bridging slice-based TCP I/O
(`Ring.write` and `user.Conn.consume_nonempty`) to the in-place TCP host API
(`Ring.free_runs_mut` + `writtenOver` + `Ring.commit` and `user.Conn.consume`).
-/

import StackProofs.Top.Glue.PollPublicTcpLifecycleOpenOps
import StackProofs.Lemmas.StackStorageSliceVec
import TcpLayer.Lemmas.Data.Ring.FreeRunsWriteSpec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

set_option autoImplicit false

namespace StackGlue.Poll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing (free_runs_write_spec ring_write_spec ring_front_spec
  ringBytes ringSlice ringSlice_getElem? ringSlice_length)
open TcpProtoSpec.HostCalls (writtenOver)
open StackEffect.StorageSliceVec

/-- The reached TCP row relation provides both native socket ring invariants. -/
theorem open_resolution_rows_ringWf
    {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws mem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃)
    {at_ : Usize} {row : fictionet_layer_tcp.conn.Conn B G}
    (hRow : layer.Rows.row mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst t.rows at_ = ok (some row)) :
    TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer ∧
      TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.recv_buffer := by
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  obtain ⟨_, _, hRowsPlus, _, _⟩ := top.witness
  obtain ⟨n, hCnt, _⟩ := hRowsPlus.1.count_ok
  have hLt : at_.val < n.val := by
    by_contra hGe
    have hNone := tcpLaws.rows.2.2.1 t.rows n at_ hCnt (by omega)
    rw [hRow] at hNone
    cases Library.ok_inj hNone
  have hSlot : TcpLayerTopInv.SlotSome mem t at_ row := ⟨n, hCnt, hLt, hRow⟩
  have hWf := hRowsPlus.1.slot_wf at_ row hSlot
  exact ⟨hWf.send_ring, hWf.recv_ring⟩

/-- The native TCP relation preserves the device MTU installed at the builder
or synchronization boundary. -/
theorem open_resolution_device_mtu
    {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws mem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃) :
    t.device_mtu = deviceMtu := by
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  exact top.clock_inv.device_mtu_eq

/-- A byte-buffer `AsRef` view is injective when equal slice views imply equal
underlying buffers. Holds for both `&mut [U8]` (`Slice U8`) and `Vec<U8>`. -/
def BufferAsRefInjective {B : Type} (r : core.convert.AsRef B (Slice U8)) : Prop :=
  ∀ {b₁ b₂ : B} {s : Slice U8}, r.as_ref b₁ = ok s → r.as_ref b₂ = ok s → b₁ = b₂

/-- Borrowed `&mut [U8]` TCP buffers have injective `AsRef`. -/
theorem borrowBufferAsRefInjective :
    BufferAsRefInjective borrowTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst := by
  intro b₁ b₂ s h₁ h₂
  change ok b₁ = ok s at h₁
  change ok b₂ = ok s at h₂
  exact (Library.ok_inj h₁).trans (Library.ok_inj h₂).symm

/-- Owned `Vec<U8>` TCP buffers have injective `AsRef`. -/
theorem vecBufferAsRefInjective :
    BufferAsRefInjective vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst := by
  intro b₁ b₂ s h₁ h₂
  unfold vecTcpMemory at h₁ h₂
  dsimp only [core.convert.AsRef.as_ref, alloc.vec.Vec.Insts.CoreConvertAsRefSlice,
    alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref] at h₁ h₂
  cases b₁ with
  | mk s₁ =>
    cases b₂ with
    | mk s₂ =>
      exact congrArg alloc.vec.Vec.mk ((Library.ok_inj h₁).trans (Library.ok_inj h₂).symm)

/-- Extract `row t i = ok val` from `row_mut t i = ok (val, back)` under `RowsLawful`. -/
theorem rowsLawful_row_of_row_mut {R T : Type} {rows : layer.Rows R T} (law : RowsLawful rows)
    {t : R} {i : Usize} {val : Option T} {back : Option T → R}
    (hmut : layer.Rows.row_mut rows t i = ok (val, back)) :
    layer.Rows.row rows t i = ok val := by
  obtain ⟨o, b, hrow, hmut0⟩ := law.1 t i
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (hmut0.symm.trans hmut)
  exact hrow

/-- Writing back the unchanged value read from `row_mut` preserves `RowsAgree`. -/
theorem rowsLawful_row_mut_unchanged {R T : Type} {rows : layer.Rows R T} (law : RowsLawful rows)
    {t : R} {i : Usize} {val : Option T} {back : Option T → R}
    (hmut : layer.Rows.row_mut rows t i = ok (val, back)) :
    RowsAgree rows (back val) t := by
  cases val with
  | none =>
    rw [law.2.2.2 t i back hmut]
    exact RowsAgree.refl rows t
  | some s =>
    have hrow := rowsLawful_row_of_row_mut law hmut
    obtain ⟨hcnt, hget⟩ := law.2.1 t i s back hmut s
    refine ⟨hcnt, fun j => ?_⟩
    rw [hget j]
    by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl, hrow]
    · rw [ite_eq_right hj]

section RingWriteBridge

variable {B : Type}
variable {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}

private theorem ring_storage_eq_of_views (lw : PoolProofs.Lawful bR bM)
    (inj : BufferAsRefInjective bR) {x y : B} (h : lw.view x = lw.view y) : x = y := by
  have hx := lw.as_ref x
  have hy := lw.as_ref y
  rw [h] at hx
  exact inj hx hy

private theorem ring_mod_index_decomp {cap start p : Nat} (hcap : 0 < cap)
    (hstart : start < cap) (hp : p < cap) :
    let i := (p + cap - start) % cap
    i < cap ∧ (start + i) % cap = p := by
  intro i
  refine ⟨Nat.mod_lt _ hcap, ?_⟩
  have h1 : (start + (p + cap - start) % cap) % cap = (start + (p + cap - start)) % cap := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : start + (p + cap - start) = p + cap := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hp]

/-- Writing 0 bytes with `Ring.write` leaves a well-formed ring unchanged. -/
theorem ring_write_zero_eq (lw : PoolProofs.Lawful bR bM) (inj : BufferAsRefInjective bR)
    {r r' : ring.Ring B} {data : Slice U8} (hwf : RingWf lw r)
    (hw : ring.Ring.write bR bM r data = ok (0#usize, r')) : r' = r := by
  obtain ⟨taken, r1, hw1, _, hlen, _, hstart, hlen1, hbytes, hout⟩ :=
    ring_write_spec lw r data hwf
  obtain ⟨h0, rfl⟩ := Library.ok_pair_inj (hw1.symm.trans hw)
  have ht0 : taken.val = 0 := by rw [h0]; rfl
  have hlenEq : r1.len = r.len := UScalar.eq_of_val_eq (by omega)
  have hstEq : lw.view r1.storage = lw.view r.storage := by
    apply Slice.ext
    apply List.ext_getElem?
    intro p
    by_cases hp : p < (lw.view r.storage).length
    · have hcap : 0 < (lw.view r.storage).length := by omega
      have hstartLt : r.start.val < (lw.view r.storage).length := hwf.2.2.1 hcap
      have hdecomp := ring_mod_index_decomp hcap hstartLt hp
      set i := (p + (lw.view r.storage).length - r.start.val) % (lw.view r.storage).length
      by_cases hi : i < r.len.val
      · have hb1 := ringSlice_getElem? (s := (lw.view r1.storage).val) (start := r1.start.val)
          (count := r1.len.val) (i := i) (by show 0 < (lw.view r1.storage).length; omega)
          (by rw [hlenEq]; exact hi)
        have hb0 := ringSlice_getElem? (s := (lw.view r.storage).val) (start := r.start.val)
          (count := r.len.val) (i := i) hcap hi
        have hbe : (ringBytes lw r1)[i]? = (ringBytes lw r)[i]? := by
          rw [hbytes, ht0, List.take_zero, List.append_nil]
        change (ringSlice (lw.view r1.storage).val r1.start.val r1.len.val)[i]? =
          (ringSlice (lw.view r.storage).val r.start.val r.len.val)[i]? at hbe
        rw [hb1, hb0, hstart] at hbe
        have hlenS : (lw.view r1.storage).val.length = (lw.view r.storage).length := hlen
        rw [hlenS] at hbe
        simpa only [hdecomp.2] using hbe
      · have hk : i - r.len.val < (lw.view r.storage).length - r.len.val := by omega
        have ho := hout (i - r.len.val) (by omega) hk
        have hidx : (r.start.val + r.len.val + (i - r.len.val)) % (lw.view r.storage).length = p := by
          have : r.start.val + r.len.val + (i - r.len.val) = r.start.val + i := by omega
          rw [this]; exact hdecomp.2
        rwa [hidx] at ho
    · rw [List.getElem?_eq_none (by show (lw.view r1.storage).length ≤ p; omega),
        List.getElem?_eq_none (by show (lw.view r.storage).length ≤ p; omega)]
  have hstor := ring_storage_eq_of_views lw inj hstEq
  cases r; cases r1
  simp only [ring.Ring.mk.injEq] at hstart hlenEq hstor ⊢
  exact ⟨hstor, hstart, hlenEq⟩

/-- Writing `count > 0` bytes with `Ring.write` matches `Ring.free_runs_mut` +
`writtenOver` (with `data.take count`) + `Ring.commit count`. -/
theorem ring_write_pos_eq_free_runs_commit (lw : PoolProofs.Lawful bR bM)
    (inj : BufferAsRefInjective bR) {r r' : ring.Ring B} {data : Slice U8} {count : Usize}
    (hwf : RingWf lw r) (hPos : 0 < count.val)
    (hw : ring.Ring.write bR bM r data = ok (count, r')) :
    let payload : Slice U8 := Slice.from (data.val.take count.val) (by
      have hd := data.property; simp only [List.length_take]; omega)
    ∃ a b back,
      ring.Ring.free_runs_mut bR bM r = ok (some (a, b), back) ∧
      let rMid := back (some (writtenOver a payload.val, writtenOver b (payload.val.drop a.val.length)))
      rMid = { r with storage := r'.storage } ∧
      ring.Ring.commit bR bM rMid count = ok r' ∧
      Slice.len payload = count := by
  intro payload
  obtain ⟨taken, r1, hw1, _, hlen, htaken, hstart, hlen1, hbytes, hout⟩ :=
    ring_write_spec lw r data hwf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hw1.symm.trans hw)
  have hcountLeData : taken.val ≤ data.length := by omega
  have hcountLeRoom : taken.val ≤ (lw.view r.storage).length - r.len.val := by omega
  have hcap : 0 < (lw.view r.storage).length := by omega
  have hstartLt : r.start.val < (lw.view r.storage).length := hwf.2.2.1 hcap
  have hpv : payload.val = data.val.take taken.val := Slice.from_val _ _
  have hPayLen : payload.val.length = taken.val := by
    rw [hpv, List.length_take]
    exact Nat.min_eq_left hcountLeData
  have hSliceLen : Slice.len payload = taken := by
    apply UScalar.eq_of_val_eq
    have hlv : (Slice.len payload).val = payload.val.length := Slice.len_val payload
    rw [hlv, hPayLen]
  obtain ⟨o, back, hfree, hnone, hsome⟩ := free_runs_write_spec lw r payload.val hwf
  cases o with
  | none => have hz := (hnone rfl).1; omega
  | some pair =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨hmidEq, _, hmidLen, hmidGet⟩ := hsome a b rfl
    set rMid := back (some (writtenOver a payload.val, writtenOver b (payload.val.drop a.val.length)))
    have hStorView : lw.view rMid.storage = lw.view r1.storage := by
      apply Slice.ext
      apply List.ext_getElem?
      intro p
      by_cases hp : p < (lw.view r.storage).length
      · have hmg := hmidGet p hp
        set st := lw.view r.storage
        set at_ := (r.start.val + r.len.val) % st.length
        have hatLt : at_ < st.length := Nat.mod_lt _ hcap
        have hcntEq : min payload.val.length (st.length - r.len.val) = taken.val := by
          rw [hPayLen]; exact Nat.min_eq_left hcountLeRoom
        rw [hcntEq] at hmg
        set first := min taken.val (st.length - at_)
        have hdecomp := ring_mod_index_decomp hcap hstartLt hp
        set i := (p + st.length - r.start.val) % st.length
        by_cases h1 : at_ ≤ p ∧ p < at_ + first
        · rw [ite_eq_left h1] at hmg
          have hiEq : (r.start.val + (r.len.val + (p - at_))) % st.length = p := by
            have hadd : (r.start.val + (r.len.val + (p - at_))) % st.length =
                (at_ + (p - at_)) % st.length := by
              rw [← Nat.add_assoc]; simp [at_, Nat.add_mod]
            rw [hadd, Nat.add_sub_of_le h1.1, Nat.mod_eq_of_lt hp]
          have hb1 := ringSlice_getElem? (s := (lw.view r1.storage).val) (start := r1.start.val)
            (count := r1.len.val) (i := r.len.val + (p - at_))
            (by show 0 < (lw.view r1.storage).length; omega) (by omega)
          have hRlen : (ringBytes lw r).length = r.len.val := by
            rw [ringBytes, ringSlice_length _ _ _ hcap]
          have hbe : (ringBytes lw r1)[r.len.val + (p - at_)]? = payload.val[p - at_]? := by
            rw [hbytes, List.getElem?_append_right (by rw [hRlen]; omega), hRlen,
              Nat.add_sub_cancel_left, hpv]
          change (ringSlice (lw.view r1.storage).val r1.start.val r1.len.val)[r.len.val + (p - at_)]? = _ at hbe
          rw [hb1, hstart] at hbe
          have hlenS : (lw.view r1.storage).val.length = st.length := hlen
          rw [hlenS, hiEq] at hbe
          exact hmg.trans hbe.symm
        · rw [ite_eq_right h1] at hmg
          by_cases h2 : p < taken.val - first
          · rw [ite_eq_left h2] at hmg
            have hiEq : (r.start.val + (r.len.val + (first + p))) % st.length = p := by
              have hadd : (r.start.val + (r.len.val + (first + p))) % st.length =
                  (at_ + (first + p)) % st.length := by
                rw [← Nat.add_assoc]; simp [at_, Nat.add_mod]
              rw [hadd]
              have hsum : at_ + (first + p) = p + st.length := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
            have hb1 := ringSlice_getElem? (s := (lw.view r1.storage).val) (start := r1.start.val)
              (count := r1.len.val) (i := r.len.val + (first + p))
              (by show 0 < (lw.view r1.storage).length; omega) (by omega)
            have hRlen : (ringBytes lw r).length = r.len.val := by
              rw [ringBytes, ringSlice_length _ _ _ hcap]
            have hbe : (ringBytes lw r1)[r.len.val + (first + p)]? = payload.val[first + p]? := by
              rw [hbytes, List.getElem?_append_right (by rw [hRlen]; omega), hRlen,
                Nat.add_sub_cancel_left, hpv]
            change (ringSlice (lw.view r1.storage).val r1.start.val r1.len.val)[r.len.val + (first + p)]? = _ at hbe
            rw [hb1, hstart] at hbe
            have hlenS : (lw.view r1.storage).val.length = st.length := hlen
            rw [hlenS, hiEq] at hbe
            exact hmg.trans hbe.symm
          · rw [ite_eq_right h2] at hmg
            by_cases hi : i < r.len.val
            · have hb1 := ringSlice_getElem? (s := (lw.view r1.storage).val) (start := r1.start.val)
                (count := r1.len.val) (i := i)
                (by show 0 < (lw.view r1.storage).length; omega) (by omega)
              have hb0 := ringSlice_getElem? (s := st.val) (start := r.start.val)
                (count := r.len.val) (i := i) hcap hi
              have hbe : (ringBytes lw r1)[i]? = (ringBytes lw r)[i]? := by
                rw [hbytes, List.getElem?_append_left (by rw [ringBytes, ringSlice_length _ _ _ hcap]; exact hi)]
              change (ringSlice (lw.view r1.storage).val r1.start.val r1.len.val)[i]? =
                (ringSlice st.val r.start.val r.len.val)[i]? at hbe
              rw [hb1, hb0, hstart] at hbe
              have hlenS : (lw.view r1.storage).val.length = st.length := hlen
              rw [hlenS, hdecomp.2] at hbe
              exact hmg.trans hbe.symm
            · have hkGe : taken.val ≤ i - r.len.val := by
                by_contra hlt
                have hmodP : (at_ + (i - r.len.val)) % st.length = p := by
                  have hadd : (at_ + (i - r.len.val)) % st.length =
                      (r.start.val + r.len.val + (i - r.len.val)) % st.length := by
                    simp [at_, Nat.add_mod]
                  rw [hadd]
                  have hsum : r.start.val + r.len.val + (i - r.len.val) = r.start.val + i := by omega
                  rw [hsum]; exact hdecomp.2
                by_cases hwrap : at_ + (i - r.len.val) < st.length
                · rw [Nat.mod_eq_of_lt hwrap] at hmodP; omega
                · have hmodSub : (at_ + (i - r.len.val)) % st.length = at_ + (i - r.len.val) - st.length := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hmodSub] at hmodP; omega
              have ho := hout (i - r.len.val) hkGe (by omega)
              have hidx : (r.start.val + r.len.val + (i - r.len.val)) % st.length = p := by
                have hsum : r.start.val + r.len.val + (i - r.len.val) = r.start.val + i := by omega
                rw [hsum]; exact hdecomp.2
              rw [hidx] at ho
              exact hmg.trans ho.symm
      · rw [List.getElem?_eq_none (by show (lw.view rMid.storage).length ≤ p; omega),
          List.getElem?_eq_none (by show (lw.view r1.storage).length ≤ p; omega)]
    have hStorEq := ring_storage_eq_of_views lw inj hStorView
    have hrMidEq : rMid = { r with storage := r1.storage } := by
      rw [hmidEq, hStorEq]
    have hCommit : ring.Ring.commit bR bM rMid taken = ok r1 := by
      rw [hrMidEq]
      unfold ring.Ring.commit
      dsimp only
      rw [lw.as_ref r1.storage, Std.bind_ok]
      have hCap1 : (Slice.len (lw.view r1.storage)).val = (lw.view r.storage).length := by
        rw [Slice.len_val]; exact hlen
      obtain ⟨rm, hrm, hrmv, -⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.sub_spec (x := Slice.len (lw.view r1.storage)) (y := r.len) (by omega))
      rw [hrm, Std.bind_ok]
      have hcnt1 : (if taken < rm then ok taken else ok rm) = ok taken := by
        by_cases hlt : taken < rm
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt]
          have : rm = taken := UScalar.eq_of_val_eq (by
            have : ¬ taken.val < rm.val := hlt; omega)
          rw [this]
      rw [hcnt1, Std.bind_ok]
      obtain ⟨ln, hln, hlnv⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := r.len) (y := taken) (by scalar_tac))
      rw [hln, Std.bind_ok]
      have hlnEq : ln = r1.len := UScalar.eq_of_val_eq (by omega)
      cases r; cases r1
      dsimp only at hstart hlnEq
      subst hstart; subst hlnEq; rfl
    exact ⟨a, b, back, hfree, hrMidEq, hCommit, hSliceLen⟩

/-- `user.Conn.consume` equals `user.Conn.consume_nonempty` when
`0 < count.val ≤ row.recv_buffer.len.val`. -/
theorem user_conn_consume_eq_nonempty {E : Type}
    {rR : core.convert.AsRef E (Slice assemble.Run)}
    {rM : core.convert.AsMut E (Slice assemble.Run)}
    (bufLw : PoolProofs.Lawful bR bM)
    {row row1 : conn.Conn B E} {count : Usize}
    (hPos : 0 < count.val) (hLe : count.val ≤ row.recv_buffer.len.val)
    (hNon : user.Conn.consume_nonempty bR bM rR rM row count = ok row1) :
    user.Conn.consume bR bM rR rM row count = ok row1 := by
  unfold user.Conn.consume_nonempty at hNon
  unfold user.Conn.consume
  have hFreed : (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) = ok count := by
    by_cases hlt : count < row.recv_buffer.len
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      have : row.recv_buffer.len = count := UScalar.eq_of_val_eq (by
        have : ¬ count.val < row.recv_buffer.len.val := hlt; omega)
      rw [this]
  rw [hFreed, Std.bind_ok]
  obtain ⟨r, hr, hNon⟩ := Library.bind_ok_inv hNon
  rw [hr, Std.bind_ok]
  obtain ⟨i, hi, hNon⟩ := Library.bind_ok_inv hNon
  rw [hi, Std.bind_ok]
  obtain ⟨self1, hs1, hNon⟩ := Library.bind_ok_inv hNon
  rw [hs1, Std.bind_ok]
  have hState : ∀ s', self1.incarnation.state = s' →
      ({ self1 with incarnation := { self1.incarnation with state := s' } } : conn.Conn B E) = self1 := by
    intro s' hs'; rw [← hs']
  have hStateAck : ∀ s', self1.incarnation.state = s' →
      ({ self1 with incarnation := { self1.incarnation with state := s', ack_owed := true }, owes := true } :
        conn.Conn B E) =
      { self1 with incarnation := { self1.incarnation with ack_owed := true }, owes := true } := by
    intro s' hs'; rw [← hs']
  have hRw : ∃ w, conn.Conn.receive_window bR bM rR rM self1 = ok w := by
    unfold conn.Conn.receive_window seq.sub0
    exact ⟨_, rfl⟩
  have hCap : ∃ c, ring.Ring.capacity bR bM self1.recv_buffer = ok c := by
    unfold ring.Ring.capacity
    rw [bufLw.as_ref self1.recv_buffer.storage, Std.bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hRw
  obtain ⟨c, hc⟩ := hCap
  rw [hw, Std.bind_ok, hc, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  have hGt0 : count > 0#usize := by change (0#usize).val < count.val; exact hPos
  cases hs : self1.incarnation.state <;>
    rw [hs] at hNon <;>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hNon ⊢
  · exact hNon
  · exact hNon
  · exact hNon
  · exact hNon
  · rw [ite_eq_left hGt0, hState _ hs, hStateAck _ hs]
    rw [hState _ hs, hw, Std.bind_ok, hc, Std.bind_ok] at hNon
    simp only [lift, Std.bind_ok] at hNon
    unfold user.Conn.consume_window_update at hNon
    exact hNon
  · rw [ite_eq_left hGt0, hState _ hs, hStateAck _ hs]
    rw [hState _ hs, hw, Std.bind_ok, hc, Std.bind_ok] at hNon
    simp only [lift, Std.bind_ok] at hNon
    unfold user.Conn.consume_window_update at hNon
    exact hNon
  · rw [ite_eq_left hGt0, hState _ hs, hStateAck _ hs]
    rw [hState _ hs, hw, Std.bind_ok, hc, Std.bind_ok] at hNon
    simp only [lift, Std.bind_ok] at hNon
    unfold user.Conn.consume_window_update at hNon
    exact hNon
  · exact hNon
  · exact hNon
  · exact hNon
  · exact hNon

end RingWriteBridge

#print axioms borrowBufferAsRefInjective
#print axioms vecBufferAsRefInjective
#print axioms ring_write_zero_eq
#print axioms ring_write_pos_eq_free_runs_commit
#print axioms user_conn_consume_eq_nonempty

#print axioms open_resolution_rows_ringWf
#print axioms open_resolution_device_mtu

end StackGlue.Poll
