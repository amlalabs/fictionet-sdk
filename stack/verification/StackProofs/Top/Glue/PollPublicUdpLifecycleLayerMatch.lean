import StackProofs.Top.Glue.PollPublicUdpLifecycleHandles
import StackProofs.Top.Glue.PollPublicUdpLifecycleOps
import StackProofs.Top.Glue.PollUdpRetainedReachabilityAudit
import FictionetLayerUdp.Groups.Udp_bind_loop0

/-! # Layer-call equivalence for `UdpSockets.bind`

Characterizes the exact sufficient premises under which the public facade
`UdpSockets.bind` matches the verified `Udp.call .Bind` transition on `us.udp`.
In the Rust source (`stack/src/sockets/udp_calls.rs`), `UdpSockets.bind` writes
directly to the addressed row via `Socket::bind` + `Socket::check_source`
rather than delegating to `Udp::bind`, so it does not check `Udp::own` on
explicit addresses, does not check `overlaps` against other rows, and does not
require `slot` to be the first unbound row. Stating those three premises
explicitly gives exact state equivalence with `Udp.call .Bind`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section BindLayerMatchAndBypass

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem bind_loop0_picks_slot
    {mem : memory.Memory UM U P Rows Addr}
    (udpRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {rows : Rows} {s4 : U32} {s6 : U128} {addrs : Addr} {port : U16} {count slot : Usize}
    (hSlotLt : slot.val < count.val)
    (hSlotNotMax : slot ≠ core.num.Usize.MAX)
    (hFirstFree : ∀ (j : Usize) (s : Socket U P), j.val < slot.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some s) → s.port ≠ 0#u16)
    (hSlotSome : ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows slot = ok (some s) ∧ s.port = 0#u16)
    (hNoOverlap : ∀ (j : Usize) (s : Socket U P) rp, j.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some s) → s.port ≠ 0#u16 →
      Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst s = ok rp →
      overlaps rp { address := none, port, remote := none } = ok false)
    {sSlot s1 s2 : Socket U P} {bo : fictionet_interface_datagrams_with_ports.BindOutcome}
    {rowBack : Option (Socket U P) → Rows}
    (hRowMut : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut rows slot = ok (some sSlot, rowBack))
    (hSockBind : Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sSlot { address := none, port, remote := none } = ok (bo, s1))
    (hCheck : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s4 s6 addrs = ok s2) :
    Udp.bind_loop0 mem rows s4 s6 addrs port count core.num.Usize.MAX 0#usize =
      ok (bo, some slot, rowBack (some s2)) := by
  have hInd : ∀ (k : Nat) (at_ free : Usize),
      count.val - at_.val = k →
      at_.val ≤ count.val →
      (at_.val ≤ slot.val → free = core.num.Usize.MAX) →
      (slot.val < at_.val → free = slot) →
      Udp.bind_loop0 mem rows s4 s6 addrs port count free at_ =
        ok (bo, some slot, rowBack (some s2)) := by
    intro k
    induction k with
    | zero =>
      intro at_ free hk hLe _ hGt
      unfold Udp.bind_loop0
      have hNotLt : ¬ (at_ < count) := by scalar_tac
      have hFreeEq : free = slot := hGt (by omega)
      rw [hFreeEq]
      simp only [hNotLt, ↓reduceIte, hRowMut, Std.bind_ok, uncurry_apply_pair, hSockBind, hCheck]
    | succ k ih =>
      intro at_ free hk hLe hLeSlot hGtSlot
      unfold Udp.bind_loop0
      have hLt : at_ < count := by scalar_tac
      simp only [hLt, ↓reduceIte]
      obtain ⟨o, _, hRead, _⟩ := udpRows.1 rows at_
      rw [hRead, Std.bind_ok]
      obtain ⟨at1, hAdd, hAt1⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      change at1.val = at_.val + 1 at hAt1
      cases o with
      | none =>
        have hNeSlot : at_ ≠ slot := by
          intro heq; subst heq
          obtain ⟨s, hS, _⟩ := hSlotSome
          rw [hRead] at hS; cases Library.ok_inj hS
        rw [hAdd, Std.bind_ok]
        exact ih at1 free (by omega) (by omega)
          (fun h => hLeSlot (by omega))
          (fun h => hGtSlot (by have : at_.val ≠ slot.val := fun hv => hNeSlot (UScalar.eq_of_val_eq hv); omega))
      | some s =>
        by_cases hPort0 : s.port = 0#u16
        · simp only [hPort0, ↓reduceIte]
          by_cases hEq : at_ = slot
          · subst hEq
            have hFreeMax : free = core.num.Usize.MAX := hLeSlot le_rfl
            rw [hFreeMax]
            simp only [↓reduceIte, Std.bind_ok, hAdd]
            exact ih at1 at_ (by omega) (by omega) (fun h => by omega) (fun _ => rfl)
          · have hGt : slot.val < at_.val := by
              by_contra hNotGt
              have hLtSlot : at_.val < slot.val := by
                have : at_.val ≠ slot.val := fun hv => hEq (UScalar.eq_of_val_eq hv); omega
              exact hFirstFree at_ s hLtSlot hRead hPort0
            have hFreeSlot : free = slot := hGtSlot hGt
            rw [hFreeSlot]
            simp only [hSlotNotMax, ↓reduceIte, Std.bind_ok, hAdd]
            exact ih at1 slot (by omega) (by omega) (fun h => by omega) (fun _ => rfl)
        · simp only [hPort0, ↓reduceIte]
          have hNeSlot : at_ ≠ slot := by
            intro heq; subst heq
            obtain ⟨s', hS', hP'⟩ := hSlotSome
            rw [hRead] at hS'; obtain rfl := Option.some.inj (Library.ok_inj hS')
            exact hPort0 hP'
          -- `Socket.receive_port` is total (`ok rp`) on any `Socket`.
          have hRp : ∃ rp, Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst
              mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              mem.coreconvertAsMutSelf_PayloadSliceU8Inst s = ok rp := by
            unfold Socket.receive_port
            exact ⟨_, rfl⟩
          obtain ⟨rp, hRpEq⟩ := hRp
          have hNoOv := hNoOverlap at_ s rp (by scalar_tac) hRead hPort0 hRpEq
          rw [hRpEq, Std.bind_ok, hNoOv, Std.bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, hAdd, Std.bind_ok]
          exact ih at1 free (by omega) (by omega)
            (fun h => hLeSlot (by omega))
            (fun h => hGtSlot (by have : at_.val ≠ slot.val := fun hv => hNeSlot (UScalar.eq_of_val_eq hv); omega))
  exact hInd count.val 0#usize core.num.Usize.MAX (by simp) (Nat.zero_le _) (fun _ => rfl) (fun h => by simp at h)

private theorem bind_loop1_picks_slot
    {mem : memory.Memory UM U P Rows Addr}
    (udpRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {rows : Rows} {s4 : U32} {s6 : U128} {addrs : Addr} {a : fictionet_core.addresses.Address}
    {port : U16} {count slot : Usize}
    (hSlotLt : slot.val < count.val)
    (hSlotNotMax : slot ≠ core.num.Usize.MAX)
    (hFirstFree : ∀ (j : Usize) (s : Socket U P), j.val < slot.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some s) → s.port ≠ 0#u16)
    (hSlotSome : ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows slot = ok (some s) ∧ s.port = 0#u16)
    (hNoOverlap : ∀ (j : Usize) (s : Socket U P) rp, j.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some s) → s.port ≠ 0#u16 →
      Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst s = ok rp →
      overlaps rp { address := some a, port, remote := none } = ok false)
    {sSlot s1 s2 : Socket U P} {bo : fictionet_interface_datagrams_with_ports.BindOutcome}
    {rowBack : Option (Socket U P) → Rows}
    (hRowMut : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut rows slot = ok (some sSlot, rowBack))
    (hSockBind : Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sSlot { address := some a, port, remote := none } = ok (bo, s1))
    (hCheck : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s4 s6 addrs = ok s2) :
    Udp.bind_loop1 mem rows s4 s6 addrs a port count core.num.Usize.MAX 0#usize =
      ok (bo, some slot, rowBack (some s2)) := by
  have hInd : ∀ (k : Nat) (at_ free : Usize),
      count.val - at_.val = k →
      at_.val ≤ count.val →
      (at_.val ≤ slot.val → free = core.num.Usize.MAX) →
      (slot.val < at_.val → free = slot) →
      Udp.bind_loop1 mem rows s4 s6 addrs a port count free at_ =
        ok (bo, some slot, rowBack (some s2)) := by
    intro k
    induction k with
    | zero =>
      intro at_ free hk hLe _ hGt
      unfold Udp.bind_loop1
      have hNotLt : ¬ (at_ < count) := by scalar_tac
      have hFreeEq : free = slot := hGt (by omega)
      rw [hFreeEq]
      simp only [hNotLt, ↓reduceIte, hRowMut, Std.bind_ok, uncurry_apply_pair, hSockBind, hCheck]
    | succ k ih =>
      intro at_ free hk hLe hLeSlot hGtSlot
      unfold Udp.bind_loop1
      have hLt : at_ < count := by scalar_tac
      simp only [hLt, ↓reduceIte]
      obtain ⟨o, _, hRead, _⟩ := udpRows.1 rows at_
      rw [hRead, Std.bind_ok]
      obtain ⟨at1, hAdd, hAt1⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      change at1.val = at_.val + 1 at hAt1
      cases o with
      | none =>
        have hNeSlot : at_ ≠ slot := by
          intro heq; subst heq
          obtain ⟨s, hS, _⟩ := hSlotSome
          rw [hRead] at hS; cases Library.ok_inj hS
        rw [hAdd, Std.bind_ok]
        exact ih at1 free (by omega) (by omega)
          (fun h => hLeSlot (by omega))
          (fun h => hGtSlot (by have : at_.val ≠ slot.val := fun hv => hNeSlot (UScalar.eq_of_val_eq hv); omega))
      | some s =>
        by_cases hPort0 : s.port = 0#u16
        · simp only [hPort0, ↓reduceIte]
          by_cases hEq : at_ = slot
          · subst hEq
            have hFreeMax : free = core.num.Usize.MAX := hLeSlot le_rfl
            rw [hFreeMax]
            simp only [↓reduceIte, Std.bind_ok, hAdd]
            exact ih at1 at_ (by omega) (by omega) (fun h => by omega) (fun _ => rfl)
          · have hGt : slot.val < at_.val := by
              by_contra hNotGt
              have hLtSlot : at_.val < slot.val := by
                have : at_.val ≠ slot.val := fun hv => hEq (UScalar.eq_of_val_eq hv); omega
              exact hFirstFree at_ s hLtSlot hRead hPort0
            have hFreeSlot : free = slot := hGtSlot hGt
            rw [hFreeSlot]
            simp only [hSlotNotMax, ↓reduceIte, Std.bind_ok, hAdd]
            exact ih at1 slot (by omega) (by omega) (fun h => by omega) (fun _ => rfl)
        · simp only [hPort0, ↓reduceIte]
          have hNeSlot : at_ ≠ slot := by
            intro heq; subst heq
            obtain ⟨s', hS', hP'⟩ := hSlotSome
            rw [hRead] at hS'; obtain rfl := Option.some.inj (Library.ok_inj hS')
            exact hPort0 hP'
          have hRp : ∃ rp, Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst
              mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              mem.coreconvertAsMutSelf_PayloadSliceU8Inst s = ok rp := ⟨_, rfl⟩
          obtain ⟨rp, hRpEq⟩ := hRp
          have hNoOv := hNoOverlap at_ s rp (by scalar_tac) hRead hPort0 hRpEq
          rw [hRpEq, Std.bind_ok, hNoOv, Std.bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, hAdd, Std.bind_ok]
          exact ih at1 free (by omega) (by omega)
            (fun h => hLeSlot (by omega))
            (fun h => hGtSlot (by have : at_.val ≠ slot.val := fun hv => hNeSlot (UScalar.eq_of_val_eq hv); omega))
  exact hInd count.val 0#usize core.num.Usize.MAX (by simp) (Nat.zero_le _) (fun _ => rfl) (fun h => by simp at h)

/-- Sufficient premises for `UdpSockets.bind` to match `Udp.call (.Bind ...)`:
when `slot` is the first unbound row below `count`, any explicit `loc.address`
is owned by `us.udp` (`Udp.own = ok true`), and no currently bound row overlaps
`loc`, a succeeding `UdpSockets.bind` produces the exact same `Udp` layer state
as `Udp.call .Bind`. -/
theorem udpSockets_bind_eq_udp_call
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint}
    {count slot : Usize} (now : U64) (out : Slice U8)
    (hCount : (udpRowsOf udp).count us.udp.rows = ok count)
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hSlotLt : slot.val < count.val)
    (hFirstFree : ∀ (j : Usize) (s : Socket U P), j.val < slot.val →
      (udpRowsOf udp).row us.udp.rows j = ok (some s) → s.port ≠ 0#u16)
    (hOwn : ∀ a, loc.address = some a → Udp.own (udpMemOf udp) us.udp a = ok true)
    (hNoOverlap : ∀ (j : Usize) (s : Socket U P) rp, j.val < count.val →
      (udpRowsOf udp).row us.udp.rows j = ok (some s) → s.port ≠ 0#u16 →
      Socket.receive_port (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst s = ok rp →
      overlaps rp { address := loc.address, port := loc.port, remote := none } = ok false)
    (hBind : sockets.udp_calls.UdpSockets.bind udp us h loc = ok (.Ok (), us')) :
    ∃ bo, Udp.call (udpMemOf udp) us.udp now
      (.Bind { address := loc.address, port := loc.port, remote := none }) out =
      ok (some (.Bound bo (some slot)), us'.udp, out) := by
  have hSlotNotMax : slot ≠ core.num.Usize.MAX := by
    intro hm
    have hM : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX, Usize.max]
    have h2 : count.val ≤ Usize.max := by scalar_tac
    rw [hm, hM] at hSlotLt; omega
  unfold sockets.udp_calls.UdpSockets.bind at hBind
  rw [hRowOf, Std.bind_ok] at hBind
  dsimp only at hBind
  by_cases hPort0 : loc.port = 0#u16
  · simp only [hPort0, ↓reduceIte] at hBind; cases (Prod.mk.inj (Library.ok_inj hBind)).1
  · simp only [hPort0, ↓reduceIte] at hBind
    obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hBind
    cases oRow with
    | none => cases (Prod.mk.inj (Library.ok_inj hBind)).1
    | some row =>
      simp only [uncurry_apply_pair] at hBind
      by_cases hRowPort : row.port = 0#u16
      · have hNotNe : (row.port != 0#u16) = false := by simp [hRowPort]
        simp only [hNotNe, Bool.false_eq_true, ↓reduceIte] at hBind
        obtain ⟨⟨bo, row1⟩, hSockBind, hBind⟩ := Library.bind_ok_inv hBind
        simp only [uncurry_apply_pair] at hBind
        cases bo with
        | Refused _ => cases (Prod.mk.inj (Library.ok_inj hBind)).1
        | Bound bp =>
          obtain ⟨row2, hCheck, hTail⟩ := Library.bind_ok_inv hBind
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
          refine ⟨.Bound bp, ?_⟩
          unfold Udp.call Udp.bind
          cases hAddr : loc.address with
          | none =>
            rw [hAddr] at hSockBind hNoOverlap
            have hLoop := bind_loop0_picks_slot udpRows hSlotLt hSlotNotMax hFirstFree
              ⟨row, hRead, hRowPort⟩ hNoOverlap hRowMut hSockBind hCheck
            simp only [hPort0, ↓reduceIte, hCount, Std.bind_ok, hLoop, uncurry_apply_pair]
          | some a =>
            have hOwnA := hOwn a hAddr
            rw [hAddr] at hSockBind hNoOverlap
            have hLoop := bind_loop1_picks_slot udpRows hSlotLt hSlotNotMax hFirstFree
              ⟨row, hRead, hRowPort⟩ hNoOverlap hRowMut hSockBind hCheck
            simp only [hOwnA, hPort0, ↓reduceIte, hCount, Std.bind_ok, hLoop, uncurry_apply_pair]
      · have hNe : (row.port != 0#u16) = true := by simp [hRowPort]
        simp only [hNe, ↓reduceIte] at hBind; cases (Prod.mk.inj (Library.ok_inj hBind)).1

end BindLayerMatchAndBypass

#print axioms udpSockets_bind_eq_udp_call

end StackGlue.Poll
