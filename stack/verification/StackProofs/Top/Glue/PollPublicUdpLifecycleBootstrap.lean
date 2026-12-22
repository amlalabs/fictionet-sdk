import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import FictionetStack.Groups.sockets_udp_BootstrapError
import FictionetStack.Groups.sockets_SocketSet_end_ipv4_bootstrap
import FictionetLayerUdp.Groups.Udp_bind_loop0
import FictionetLayerUdp.Groups.Udp_call

/-! # Public IPv4 bootstrap facade operations and exact `Udp.call` equivalence

Proves `UdpSocketTableInv` preservation and unconditional `Udp.call`
equivalence for `SocketSet.permit_ipv4_bootstrap` (matching
`ToUdp.PermitBootstrap`) and `SocketSet.end_ipv4_bootstrap` (matching
`ToUdp.EndBootstrap`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section BootstrapFacadeOperations

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `SocketSet.end_ipv4_bootstrap` preserves `ss.tcp`, `ss.config_gen`,
`UdpSocketTableInv`, `too_big`, and `chosen`. -/
theorem socketSet_end_ipv4_bootstrap_preserves_tableInv
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss ss' : Socks} {h : sockets.UdpHandle} {res : core.result.Result Unit sockets.InvalidHandle}
    (inv : UdpSocketTableInv udp ss.udp) (hNz : h.tag ≠ 0#u64)
    (hEnd : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ss'.tcp = ss.tcp ∧ ss'.config_gen = ss.config_gen ∧
    ss'.udp.count = ss.udp.count ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧ ss'.udp.udp.chosen = ss.udp.udp.chosen ∧
    UdpSocketTableInv udp ss'.udp := by
  unfold sockets.SocketSet.end_ipv4_bootstrap at hEnd
  obtain ⟨r, hRowOf, hEnd⟩ := Library.bind_ok_inv hEnd
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hEnd
    obtain ⟨_, _, hEnd⟩ := Library.bind_ok_inv hEnd
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd)
    exact ⟨rfl, rfl, rfl, rfl, rfl, inv⟩
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hEnd
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨u', hEndUdp, hEnd⟩ := Library.bind_ok_inv hEnd
    have hUShape : ∃ tRows, u' = { ss.udp.udp with rows := tRows } ∧
        (udpRowsOf udp).count tRows = (udpRowsOf udp).count ss.udp.udp.rows ∧
        ∀ j, j ≠ slot → (udpRowsOf udp).row tRows j = (udpRowsOf udp).row ss.udp.udp.rows j := by
      unfold Udp.end_bootstrap at hEndUdp
      obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 ss.udp.udp.rows slot
      rw [hRowMut, Std.bind_ok] at hEndUdp
      cases oRow with
      | none =>
        obtain rfl := Library.ok_inj hEndUdp
        rw [udpRows.2.2.2 ss.udp.udp.rows slot rowBack hRowMut]
        exact ⟨ss.udp.udp.rows, rfl, rfl, fun _ _ => rfl⟩
      | some row =>
        obtain rfl := Library.ok_inj hEndUdp
        obtain ⟨hc, hr⟩ := udpRows.2.1 ss.udp.udp.rows slot row rowBack hRowMut { row with bootstrap := .Off }
        exact ⟨_, rfl, hc, fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]⟩
    obtain ⟨tRows, rfl, hRowsCnt, hOtherRows⟩ := hUShape
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw ss.udp.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hEnd
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hEnd
    obtain ⟨⟨sc, b⟩, _, hEnd⟩ := Library.bind_ok_inv hEnd
    simp only [uncurry_apply_pair] at hEnd
    cases b with
    | true =>
      simp only [↓reduceIte] at hEnd
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd)
      let eNew : sockets.UdpEntry :=
        { eSlot with pending := { eSlot.pending with source := sc, len := core.num.Usize.MAX } }
      have hRefNew := hView0 (es.set_opt slot (some eNew)) (by simp [Slice.length, Slice.set_opt_val_eq])
      exact ⟨rfl, rfl, rfl, rfl, rfl,
        inv.of_named_slot_update (eNew := eNew) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew
          hRowsCnt hOtherRows⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hEnd
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd)
      let eNew : sockets.UdpEntry :=
        { eSlot with pending := { eSlot.pending with source := sc } }
      have hRefNew := hView0 (es.set_opt slot (some eNew)) (by simp [Slice.length, Slice.set_opt_val_eq])
      exact ⟨rfl, rfl, rfl, rfl, rfl,
        inv.of_named_slot_update (eNew := eNew) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew
          hRowsCnt hOtherRows⟩

private theorem revoke_ended_preserves_tx_len
    {mem : memory.Memory UM U P Rows Addr}
    (udpRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp UM U P Rows Addr} {port : U16}
    (hRev : Udp.revoke_ended mem s port = ok s') :
    ∃ tRows, s' = { s with rows := tRows } ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count tRows =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows ∧
      ∀ j sock', mem.fictionet_corelayerRowsSelf_RowsSocketInst.row tRows j = ok (some sock') →
        ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sock) ∧
          sock'.tx.len = sock.tx.len := by
  unfold Udp.revoke_ended at hRev
  obtain ⟨count, _, hRev⟩ := Library.bind_ok_inv hRev
  have hLoop : ∀ (k : Nat) (rows rows' : Rows) (at_ : Usize),
      count.val - at_.val = k →
      Udp.revoke_ended_loop mem rows port count at_ = ok rows' →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows' =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows ∧
      ∀ j sock', mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' j = ok (some sock') →
        ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some sock) ∧
          sock'.tx.len = sock.tx.len := by
    intro k
    induction k with
    | zero =>
      intro rows rows' at_ hk hL
      unfold Udp.revoke_ended_loop at hL
      have hNotLt : ¬ (at_ < count) := by scalar_tac
      simp only [hNotLt, ↓reduceIte] at hL
      obtain rfl := Library.ok_inj hL
      exact ⟨rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
    | succ k ih =>
      intro rows rows' at_ hk hL
      unfold Udp.revoke_ended_loop at hL
      have hLt : at_ < count := by scalar_tac
      simp only [hLt, ↓reduceIte] at hL
      obtain ⟨oRow, rowBack, hRowR, hRowMut⟩ := udpRows.1 rows at_
      rw [hRowMut, Std.bind_ok] at hL
      obtain ⟨rows1, hStep, hL⟩ := Library.bind_ok_inv hL
      obtain ⟨at1, hAdd, hRec⟩ := Library.bind_ok_inv hL
      have hAt1 : at1.val = at_.val + 1 := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hx] at hAdd; obtain rfl := Library.ok_inj hAdd; exact hxv
      have hStepProps : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows1 =
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows ∧
          ∀ j sock', mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows1 j = ok (some sock') →
            ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some sock) ∧
              sock'.tx.len = sock.tx.len := by
        cases oRow with
        | none =>
          obtain rfl := Library.ok_inj hStep
          rw [udpRows.2.2.2 rows at_ rowBack hRowMut]
          exact ⟨rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
        | some row =>
          obtain ⟨q, hQ, hRet⟩ := Library.bind_ok_inv hStep
          obtain rfl := Library.ok_inj hRet
          have hQLen : q.len = row.tx.len := by
            unfold Queue.revoke_unspecified at hQ
            obtain ⟨_, _, hQ⟩ := Library.bind_ok_inv hQ
            obtain ⟨_, _, hQ⟩ := Library.bind_ok_inv hQ
            obtain rfl := Library.ok_inj hQ
            rfl
          obtain ⟨hc, hr⟩ := udpRows.2.1 rows at_ row rowBack hRowMut { row with tx := q }
          refine ⟨hc, fun j sock' hRj => ?_⟩
          rw [hr j] at hRj
          by_cases hEq : j = at_
          · subst hEq; simp only [↓reduceIte] at hRj
            obtain rfl := Option.some.inj (Library.ok_inj hRj)
            exact ⟨row, hRowR, hQLen⟩
          · simp only [hEq, ↓reduceIte] at hRj
            exact ⟨sock', hRj, rfl⟩
      obtain ⟨hc2, hr2⟩ := ih rows1 rows' at1 (by omega) hRec
      refine ⟨hc2.trans hStepProps.1, fun j sock' hRj => ?_⟩
      obtain ⟨s1, hs1, hl1⟩ := hr2 j sock' hRj
      obtain ⟨s0, hs0, hl0⟩ := hStepProps.2 j s1 hs1
      exact ⟨s0, hs0, hl1.trans hl0⟩
  obtain ⟨tRows, hL, hTail⟩ := Library.bind_ok_inv hRev
  obtain rfl := Library.ok_inj hTail
  obtain ⟨hc, hr⟩ := hLoop count.val s.rows tRows 0#usize (by change count.val - 0 = count.val; omega) hL
  exact ⟨tRows, rfl, hc, hr⟩

/-- `SocketSet.permit_ipv4_bootstrap` preserves `ss.tcp`, `UdpSocketTableInv`,
`entries`, `count`, `too_big`, and `chosen`. -/
theorem socketSet_permit_ipv4_bootstrap_preserves_tableInv
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {ss ss' : Socks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.udp.BootstrapError}
    (inv : UdpSocketTableInv udp ss.udp)
    (hPerm : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ss'.tcp = ss.tcp ∧
    ss'.udp.entries = ss.udp.entries ∧ ss'.udp.count = ss.udp.count ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧ ss'.udp.udp.chosen = ss.udp.udp.chosen ∧
    UdpSocketTableInv udp ss'.udp := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at hPerm
  obtain ⟨r, _, hPerm⟩ := Library.bind_ok_inv hPerm
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPerm)
    exact ⟨rfl, rfl, rfl, rfl, rfl, inv⟩
  | Ok slot =>
    obtain ⟨⟨r1, u'⟩, hPermUdp, hPerm⟩ := Library.bind_ok_inv hPerm
    have hUProps : ∃ tRows, u' = { ss.udp.udp with rows := tRows } ∧
        (udpRowsOf udp).count tRows = (udpRowsOf udp).count ss.udp.udp.rows ∧
        ∀ j sock', (udpRowsOf udp).row tRows j = ok (some sock') →
          ∃ sock, (udpRowsOf udp).row ss.udp.udp.rows j = ok (some sock) ∧ sock'.tx.len = sock.tx.len := by
      unfold Udp.permit_bootstrap at hPermUdp
      obtain ⟨b, _, hPermUdp⟩ := Library.bind_ok_inv hPermUdp
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPermUdp
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPermUdp)
        exact ⟨ss.udp.udp.rows, rfl, rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
      | true =>
        simp only [↓reduceIte] at hPermUdp
        obtain ⟨oRow, _, hPermUdp⟩ := Library.bind_ok_inv hPermUdp
        cases oRow with
        | none =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPermUdp)
          exact ⟨ss.udp.udp.rows, rfl, rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
        | some s =>
          obtain ⟨held, _, hPermUdp⟩ := Library.bind_ok_inv hPermUdp
          split at hPermUdp
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPermUdp)
            exact ⟨ss.udp.udp.rows, rfl, rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
          · split at hPermUdp
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPermUdp)
              exact ⟨ss.udp.udp.rows, rfl, rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
            · obtain ⟨b3, _, hPermUdp⟩ := Library.bind_ok_inv hPermUdp
              cases b3 with
              | true =>
                simp only [↓reduceIte] at hPermUdp
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPermUdp)
                exact ⟨ss.udp.udp.rows, rfl, rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hPermUdp
                obtain ⟨u1, hU1, hPermUdp⟩ := Library.bind_ok_inv hPermUdp
                have hU1Props : ∃ rows1, u1 = { ss.udp.udp with rows := rows1 } ∧
                    (udpRowsOf udp).count rows1 = (udpRowsOf udp).count ss.udp.udp.rows ∧
                    ∀ j sock', (udpRowsOf udp).row rows1 j = ok (some sock') →
                      ∃ sock, (udpRowsOf udp).row ss.udp.udp.rows j = ok (some sock) ∧ sock'.tx.len = sock.tx.len := by
                  cases held with
                  | true =>
                    simp only [↓reduceIte] at hU1; obtain rfl := Library.ok_inj hU1
                    exact ⟨ss.udp.udp.rows, rfl, rfl, fun _ sock' hr => ⟨sock', hr, rfl⟩⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hU1
                    exact revoke_ended_preserves_tx_len udpRows hU1
                obtain ⟨rows1, rfl, hc1, hr1⟩ := hU1Props
                obtain ⟨o1, rowBack1, hRead1, hMut1⟩ := udpRows.1 rows1 slot
                rw [hMut1, Std.bind_ok] at hPermUdp
                cases o1 with
                | none =>
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPermUdp)
                  rw [udpRows.2.2.2 rows1 slot rowBack1 hMut1]
                  exact ⟨rows1, rfl, hc1, hr1⟩
                | some s1 =>
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPermUdp)
                  obtain ⟨hc2, hr2⟩ := udpRows.2.1 rows1 slot s1 rowBack1 hMut1
                    { s1 with bootstrap := .Acquiring }
                  refine ⟨_, rfl, hc2.trans hc1, fun j sock' hRj => ?_⟩
                  rw [hr2 j] at hRj
                  by_cases hEq : j = slot
                  · subst hEq; simp only [↓reduceIte] at hRj
                    obtain rfl := Option.some.inj (Library.ok_inj hRj)
                    exact hr1 j s1 hRead1
                  · simp only [hEq, ↓reduceIte] at hRj
                    exact hr1 j sock' hRj
    obtain ⟨tRows, rfl, hRowsCnt, hTxSame⟩ := hUProps
    have hInv' : UdpSocketTableInv udp { ss.udp with udp := { ss.udp.udp with rows := tRows } } := by
      refine inv.of_frame rfl rfl hRowsCnt
        (fun es0 hR0 => ⟨es0, hR0, rfl, fun _ _ _ h1 h2 => by
          obtain rfl := Option.some.inj (h2.symm.trans h1); exact ⟨rfl, rfl, rfl⟩⟩) ?_
      intro i es0 ei sock' hR0 hGi hFi hRi
      obtain ⟨sock, hOrig, hLenEq⟩ := hTxSame i sock' hRi
      obtain ⟨n, _, es1, hR1, hLen1, _, hEnt1⟩ := inv.count
      obtain rfl := Library.ok_inj (hR0.symm.trans hR1)
      have hiLt : i.val < n.val := by
        rw [slice_getElem?_eq_val] at hGi
        rw [← hLen1, Slice.length]
        exact (List.getElem?_eq_some_iff.mp hGi).1
      rw [hLenEq]
      exact ((hEnt1 i ei hiLt hGi).2.2 hFi).2 sock hOrig
    cases r1 with
    | Ok _ =>
      obtain ⟨_, _, hPerm⟩ := Library.bind_ok_inv hPerm
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPerm)
      exact ⟨rfl, rfl, rfl, rfl, rfl, hInv'⟩
    | Err _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPerm)
      exact ⟨rfl, rfl, rfl, rfl, rfl, hInv'⟩

/-- Unconditional layer-call equivalence: `SocketSet.permit_ipv4_bootstrap`
either returns `InvalidHandle` leaving `ss` unchanged, or matches
`Udp.call (ToUdp.PermitBootstrap slot)` verbatim on `ss.udp.udp`. -/
theorem socketSet_permit_ipv4_bootstrap_eq_udp_call
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss ss' : Socks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.udp.BootstrapError}
    (now : U64) (out : Slice U8)
    (hPerm : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ss'.tcp = ss.tcp ∧
    (ss'.udp.udp = ss.udp.udp ∨
      ∃ slot ans,
        sockets.udp.UdpSockets.row_of udp ss.udp h = ok (.Ok slot) ∧
        Udp.call (udpMemOf udp) ss.udp.udp now (.PermitBootstrap slot) out =
          ok (ans, ss'.udp.udp, out)) := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at hPerm
  obtain ⟨r, hRowOf, hPerm⟩ := Library.bind_ok_inv hPerm
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPerm)
    exact ⟨rfl, Or.inl rfl⟩
  | Ok slot =>
    obtain ⟨⟨r1, u'⟩, hPermUdp, hPerm⟩ := Library.bind_ok_inv hPerm
    cases r1 with
    | Ok _ =>
      obtain ⟨_, _, hPerm⟩ := Library.bind_ok_inv hPerm
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPerm)
      refine ⟨rfl, Or.inr ⟨slot, some (.Bootstrap slot .Permitted), hRowOf, ?_⟩⟩
      simp [Udp.call, hPermUdp]
    | Err _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPerm)
      refine ⟨rfl, Or.inr ⟨slot, some (.Bootstrap slot .Refused), hRowOf, ?_⟩⟩
      simp [Udp.call, hPermUdp]

/-- Unconditional layer-call equivalence: `SocketSet.end_ipv4_bootstrap` either
returns `InvalidHandle` leaving `ss` unchanged, or matches
`Udp.call (ToUdp.EndBootstrap slot)` verbatim on `ss.udp.udp`. -/
theorem socketSet_end_ipv4_bootstrap_eq_udp_call
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss ss' : Socks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (now : U64) (out : Slice U8)
    (hEnd : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ss'.tcp = ss.tcp ∧
    (ss'.udp.udp = ss.udp.udp ∨
      ∃ slot ans,
        sockets.udp.UdpSockets.row_of udp ss.udp h = ok (.Ok slot) ∧
        Udp.call (udpMemOf udp) ss.udp.udp now (.EndBootstrap slot) out =
          ok (ans, ss'.udp.udp, out)) := by
  unfold sockets.SocketSet.end_ipv4_bootstrap at hEnd
  obtain ⟨r, hRowOf, hEnd⟩ := Library.bind_ok_inv hEnd
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hEnd
    obtain ⟨_, _, hEnd⟩ := Library.bind_ok_inv hEnd
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd)
    exact ⟨rfl, Or.inl rfl⟩
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hEnd
    obtain ⟨u', hEndUdp, hEnd⟩ := Library.bind_ok_inv hEnd
    obtain ⟨⟨_, _⟩, _, hEnd⟩ := Library.bind_ok_inv hEnd
    obtain ⟨⟨o, _⟩, _, hEnd⟩ := Library.bind_ok_inv hEnd
    have hEqU : ss'.tcp = ss.tcp ∧ ss'.udp.udp = u' := by
      cases o with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd); exact ⟨rfl, rfl⟩
      | some e =>
        obtain ⟨⟨_, b⟩, _, hEnd⟩ := Library.bind_ok_inv hEnd
        simp only [uncurry_apply_pair] at hEnd
        cases b with
        | true =>
          simp only [↓reduceIte] at hEnd
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd); exact ⟨rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hEnd
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd); exact ⟨rfl, rfl⟩
    refine ⟨hEqU.1, Or.inr ⟨slot, some (.Bootstrap slot .Ended), hRowOf, ?_⟩⟩
    rw [hEqU.2]
    simp [Udp.call, hEndUdp]

end BootstrapFacadeOperations

#print axioms socketSet_end_ipv4_bootstrap_preserves_tableInv
#print axioms socketSet_permit_ipv4_bootstrap_preserves_tableInv
#print axioms socketSet_permit_ipv4_bootstrap_eq_udp_call
#print axioms socketSet_end_ipv4_bootstrap_eq_udp_call

end StackGlue.Poll
