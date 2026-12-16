import StackProofs.Top.Glue.PollPublicUdpLifecycleHandles
import StackProofs.Top.Glue.PollPublicUdpLifecycleOps
import StackProofs.Top.Glue.PollUdpRetainedReachabilityAudit
import FictionetLayerUdp.Groups.Udp_bind_loop0
import UdpLayer.Effect.BindAt

/-! Native checked bind and the legacy first-free raw bind comparison.
The raw operation remains a separate API. This comparison is for existing
fixtures that prove the caller's named row is the first available row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim fictionet_interface_datagrams_with_ports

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

private theorem find_free_picks_slot
    {mem : memory.Memory UM U P Rows Addr} (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : Udp UM U P Rows Addr} {count slot : Usize} {row : Socket U P}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count)
    (inside : slot.val < count.val)
    (first : ∀ (j : Usize) (sock : Socket U P), j.val < slot.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows j = ok (some sock) → sock.port ≠ 0#u16)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows slot = ok (some row))
    (free : row.port = 0#u16) :
    Udp.find_free_row mem u = ok (some slot) := by
  have search : ∀ (k : Nat) (i : Usize), slot.val - i.val = k → i.val ≤ slot.val →
      Udp.find_free_row_loop mem u.rows count i = ok (some slot) := by
    intro k
    induction k with
    | zero =>
        intro i distance le
        have same : i = slot := UScalar.eq_of_val_eq (by omega)
        subst i
        have lt : slot < count := by scalar_tac
        rw [Udp.find_free_row_loop]
        simp only [lt, ↓reduceIte, read, Std.bind_ok, free]
    | succ k ih =>
        intro i distance le
        have before : i.val < slot.val := by omega
        have lt : i < count := by scalar_tac
        obtain ⟨current, _, rowRead, _⟩ := rows.1 u.rows i
        obtain ⟨j, next, jVal⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        change j.val = i.val + 1 at jVal
        have rest := ih j (by omega) (by omega)
        rw [Udp.find_free_row_loop]
        simp only [lt, ↓reduceIte, rowRead, Std.bind_ok]
        cases current with
        | none => simpa only [next, Std.bind_ok] using rest
        | some sock =>
            simp only [first i sock before rowRead, ↓reduceIte, next, Std.bind_ok]
            exact rest
  rw [Udp.find_free_row, countRead, Std.bind_ok]
  exact search slot.val 0#usize (by simp) (Nat.zero_le _)

/-- Existing first-free fixtures have exactly the same raw layer output.
The public checked call itself can bind any named free row. -/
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
    rw [hm, hM] at hSlotLt
    omega
  have receipt := udpSockets_checked_bind_of_run hBind
  generalize resultEq : (core.result.Result.Ok () : core.result.Result Unit sockets.udp.BindError) =
    status at receipt
  cases receipt with
  | invalidHandle | missingRow | occupiedRow => cases resultEq
  | checked actual row outcome final lookup read free bindAt =>
      have selected := Library.ok_inj (lookup.symm.trans hRowOf)
      have sameSlot := core.result.Result.Ok.inj selected
      subst actual
      cases outcome with
      | Refused reason => cases reason <;> cases resultEq
      | Bound answer =>
          refine ⟨.Bound answer, ?_⟩
          have bind := (bind_at_effect (udpMemOf udp) _ _ _ _ _).mp bindAt
          change Udp.call (udpMemOf udp) us.udp now
            (.Bind { address := loc.address, port := loc.port, remote := none }) out =
            ok (some (.Bound (.Bound answer) (some slot)), final, out)
          cases bind with
          | named _ _ _ fixed _ result =>
              cases result with
              | wrote writer bound checked =>
                  change loc.port ≠ 0#u16 at fixed
                  unfold Udp.call Udp.bind
                  cases address : loc.address with
                  | none =>
                      rw [address] at hNoOverlap bound
                      have scan := bind_loop0_picks_slot udpRows hSlotLt hSlotNotMax hFirstFree
                        ⟨row, read, free⟩ hNoOverlap writer bound checked
                      simp only [fixed, ↓reduceIte, hCount, Std.bind_ok, scan, uncurry_apply_pair]
                  | some a =>
                      have own := hOwn a address
                      rw [address] at hNoOverlap bound
                      have scan := bind_loop1_picks_slot udpRows hSlotLt hSlotNotMax hFirstFree
                        ⟨row, read, free⟩ hNoOverlap writer bound checked
                      simp only [own, Std.bind_ok, ↓reduceIte, fixed, hCount, scan, uncurry_apply_pair]
          | drawn _ _ _ zero draw selection result =>
              cases result with
              | @wrote back _ _ last _ writer bound checked =>
                  change loc.port = 0#u16 at zero
                  have pick := find_free_picks_slot udpRows hCount hSlotLt hFirstFree read free
                  unfold Udp.call Udp.bind
                  have rawEphemeral : Udp.bind_ephemeral (udpMemOf udp) us.udp
                      { address := loc.address, port := loc.port, remote := none } =
                      ok (.Bound (.Bound answer) (some slot),
                        { UdpLayerSim.drewPort us.udp with rows := back (some last) }) := by
                    unfold Udp.bind_ephemeral
                    rw [pick, Std.bind_ok]
                    dsimp only
                    rw [draw, Std.bind_ok]
                    simp only [UdpLayerSim.drewPort] at selection writer bound checked
                    simp only [lift, Std.bind_ok, selection, writer, bound, checked,
                      uncurry_apply_pair]
                  cases address : loc.address with
                  | none =>
                      rw [address, zero] at rawEphemeral
                      simp only [zero, ↓reduceIte, rawEphemeral, Std.bind_ok, uncurry_apply_pair]
                  | some a =>
                      have own := hOwn a address
                      rw [address, zero] at rawEphemeral
                      simp only [own, Std.bind_ok, ↓reduceIte, zero, rawEphemeral, uncurry_apply_pair]

end BindLayerMatchAndBypass

#print axioms udpSockets_bind_eq_udp_call

end StackGlue.Poll
