import StackProofs.Top.Glue.PollAddressedTransportReplay
import StackProofs.Top.Glue.PollUdpActiveReplay
import StackProofs.Top.Glue.PollTcpEgressConcreteCache

/-! Unconditional UDP row-table count and `PrefixUdp` / `ConcreteSocketsReady`
preservation across every native `InterfaceOf.udp_step` branch from
`RowsLawful` alone (zero `activeReadable` caller premise). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpRowsCount

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "UdpMem" => fictionet_layer_udp.memory.Memory UM U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr

private abbrev UdpRowsOf (mem : UdpMem) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem udp_row_mut_back_none {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {rows : Rows} {idx : Usize}
    {back : Option (fictionet_layer_udp.Socket U P) → Rows} {n : Usize}
    (hcnt : (UdpRowsOf mem).count rows = ok n)
    (hrm : (UdpRowsOf mem).row_mut rows idx = ok (none, back)) :
    (UdpRowsOf mem).count (back none) = ok n := by
  rw [law.2.2.2 _ _ _ hrm]; exact hcnt

private theorem udp_row_mut_back_some {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {rows : Rows} {idx : Usize} {s : fictionet_layer_udp.Socket U P}
    {back : Option (fictionet_layer_udp.Socket U P) → Rows} {n : Usize}
    (hcnt : (UdpRowsOf mem).count rows = ok n)
    (hrm : (UdpRowsOf mem).row_mut rows idx = ok (some s, back))
    (s' : fictionet_layer_udp.Socket U P) :
    (UdpRowsOf mem).count (back (some s')) = ok n :=
  (law.2.1 _ _ _ _ hrm s').1.trans hcnt

private theorem udp_clear_deferred_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {u u' : UdpState} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.clear_deferred mem u = ok u') :
    (UdpRowsOf mem).count u'.rows = ok n := by
  have hrows : UdpLayerSim.RowsOk (UdpRowsOf mem) := by
    obtain ⟨read, write, past, noneBack⟩ := law
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨read, write⟩, past, noneBack⟩
  obtain ⟨after, clear⟩ := UdpLayerSim.clear_deferred_loop_spec mem hrows n n.val 0#usize u.rows
    (by simp) (by simp) hcnt
  unfold fictionet_layer_udp.Udp.clear_deferred at h
  rw [hcnt, bind_ok, clear.loop, bind_ok] at h
  cases Library.ok_inj h
  exact clear.row_count

private theorem udp_next_sender_maybe_deferred_keeps_count {mem : UdpMem}
    (law : RowsLawful (UdpRowsOf mem)) {u u' : UdpState} {now : U64} {atOpt : Option Usize} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (atOpt, u')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at h
  split at h
  · obtain ⟨u1, hcd, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    exact udp_clear_deferred_keeps_count law hcnt hcd
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    exact hcnt

private theorem udp_prepare_unspecified_keeps_count {mem : UdpMem}
    {u u' : UdpState} {at_ : Usize} {m : fictionet_layer_udp.Meta}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.prepare_unspecified mem u at_ m = ok (o, u')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.prepare_unspecified at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2; exact hcnt
  · cases (Library.ok_pair_inj h).2; exact hcnt

private theorem udp_prepare_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {u u' : UdpState} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem u now = ok (o, u')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at h
  cases hse : u.send_error with
  | some _ => simp only [hse] at h; cases (Library.ok_pair_inj h).2; exact hcnt
  | none =>
    simp only [hse] at h
    obtain ⟨⟨u1, atOpt⟩, hsel, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hcnt1 : (UdpRowsOf mem).count u1.rows = ok n := by
      split at hsel
      · obtain ⟨_, _, hsel⟩ := Library.bind_ok_inv hsel
        cases (Library.ok_pair_inj hsel).1; exact hcnt
      · obtain ⟨⟨_, u2⟩, hmd, hsel⟩ := Library.bind_ok_inv hsel
        simp only [uncurry_apply_pair] at hsel
        cases (Library.ok_pair_inj hsel).1
        exact udp_next_sender_maybe_deferred_keeps_count law hcnt hmd
    cases atOpt with
    | none => cases (Library.ok_pair_inj h).2; exact hcnt1
    | some _ =>
      obtain ⟨mo, _, h⟩ := Library.bind_ok_inv h
      cases mo with
      | none => cases (Library.ok_pair_inj h).2; exact hcnt1
      | some _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · exact udp_prepare_unspecified_keeps_count hcnt1 h
        · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2; exact hcnt1
          · cases (Library.ok_pair_inj h).2; exact hcnt1

private theorem udp_emit_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {u u' : UdpState} {now : U64} {buf out : Slice U8} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      mem u now buf = ok (u', out)) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hrm, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    cases (Library.ok_pair_inj h).1
    exact udp_row_mut_back_none law hcnt hrm
  | some s =>
    obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
    cases o1 with
    | none =>
      cases (Library.ok_pair_inj h).1
      exact udp_row_mut_back_some law hcnt hrm s
    | some _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · cases (Library.ok_pair_inj h).1
        exact udp_row_mut_back_some law hcnt hrm s
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).1
        exact udp_row_mut_back_some law hcnt hrm _

private theorem udp_deferred_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {u u' : UdpState} {now : U64} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      mem u now = ok u') :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    fictionet_layer_udp.Udp.deferred_chosen at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨⟨o, back⟩, hrm, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rows', hrows', h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    have hcnt' : (UdpRowsOf mem).count rows' = ok n := by
      cases o with
      | none =>
        cases Library.ok_inj hrows'
        exact udp_row_mut_back_none law hcnt hrm
      | some _ =>
        cases Library.ok_inj hrows'
        exact udp_row_mut_back_some law hcnt hrm _
    split at h <;> (cases Library.ok_inj h; exact hcnt')
  · cases Library.ok_inj h; exact hcnt

private theorem udp_waiting_for_v6_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {u u' : UdpState} {hop : U64} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
      mem u hop = ok u') :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at h
  obtain ⟨⟨o, back⟩, hrm, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    dsimp only at h
    cases Library.ok_inj h
    exact udp_row_mut_back_none law hcnt hrm
  | some s =>
    dsimp only at h
    split at h <;> (cases Library.ok_inj h; exact udp_row_mut_back_some law hcnt hrm _)

private theorem udp_refuse_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {u u' : UdpState} {at_ : Usize} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.refuse mem u at_ = ok u') :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.refuse at h
  obtain ⟨⟨o, back⟩, hrm, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Library.ok_inj h
    exact udp_row_mut_back_none law hcnt hrm
  | some _ =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact udp_row_mut_back_some law hcnt hrm _

private theorem udp_unsent_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {u u' : UdpState} {now : U64} {why : fictionet_interface_datagrams.SendRefusal} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      mem u now why = ok u') :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at h
  obtain ⟨u1, href, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact udp_refuse_keeps_count law (u := { u with chosen := core.num.Usize.MAX }) (u' := u1) hcnt href

private theorem prepare_udp_ip_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {st st' : Stack R MB} {u u' : UdpState} {step : tx.UdpIpStep} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : tx.Stack.prepare_udp_ip mem st u = ok (step, st', u')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, u1⟩, hprep, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have h1 := udp_prepare_keeps_count law hcnt hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
    | Later =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact udp_deferred_keeps_count law h1 hdef
    | Never _ =>
      obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact udp_unsent_keeps_count law h1 huns

private theorem prepare_udp_unresolved_eth_keeps_count {mem : UdpMem}
    (law : RowsLawful (UdpRowsOf mem))
    {st st' : Stack R MB} {u u' : UdpState} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : tx.Stack.prepare_udp_unresolved_eth mem st u now req = ok (st', u')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold tx.Stack.prepare_udp_unresolved_eth at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨u1, hw, h⟩ := Library.bind_ok_inv h
  have h1 : (UdpRowsOf mem).count u1.rows = ok n := by
    cases o with
    | none => cases Library.ok_inj hw; exact hcnt
    | some _ => exact udp_waiting_for_v6_keeps_count law hcnt hw
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact udp_deferred_keeps_count law h1 hdef

private theorem prepare_udp_eth_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {st st' : Stack R MB} {u u' : UdpState} {step : tx.UdpEthStep} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : tx.Stack.prepare_udp_eth mem st u = ok (step, st', u')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, u1⟩, hprep, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have h1 := udp_prepare_keeps_count law hcnt hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at h
    obtain ⟨⟨sending, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases st_to with
      | Now _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1)
      | Later =>
        obtain ⟨⟨_, u2⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact prepare_udp_unresolved_eth_keeps_count law h1 hdef
      | Never _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        exact udp_unsent_keeps_count law h1 huns
    | Later =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact udp_deferred_keeps_count law h1 hdef
    | Never _ =>
      obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact udp_unsent_keeps_count law h1 huns

private theorem emit_udp_ip_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {st st' : Stack R MB} {u u' : UdpState} {plan : tx.IpPlan} {buf out' : Slice U8} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : tx.Stack.emit_udp_ip mem st u plan buf = ok (st', u', out')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold tx.Stack.emit_udp_ip at h; dsimp only at h; split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
    exact udp_emit_keeps_count law hcnt hemit
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact hcnt

private theorem emit_udp_eth_keeps_count {mem : UdpMem} (law : RowsLawful (UdpRowsOf mem))
    {st st' : Stack R MB} {u u' : UdpState} {plan : tx.EthPlan} {buf out' : Slice U8} {n : Usize}
    (hcnt : (UdpRowsOf mem).count u.rows = ok n)
    (h : tx.Stack.emit_udp_eth mem st u plan buf = ok (st', u', out')) :
    (UdpRowsOf mem).count u'.rows = ok n := by
  unfold tx.Stack.emit_udp_eth at h; dsimp only at h; split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact udp_emit_keeps_count law hcnt hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact udp_emit_keeps_count law hcnt hemit
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact hcnt

/-- Every returned `InterfaceOf.udp_step` (both media, all native `prepare`,
`emit`, `deferred`, `waiting_for_v6`, `unsent`, and `refuse` branches) preserves
the UDP row-table count from `RowsLawful` alone (zero `activeReadable` premise). -/
theorem udp_step_keeps_rows_count
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (readable : ∃ n, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ready.sockets.udp.udp.rows = ok n)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    ∃ n, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      after.sockets.udp.udp.rows = ok n := by
  rcases after with ⟨aI, aD, aS⟩
  dsimp only [EgressState.toTuple] at step ⊢
  obtain ⟨n, hcnt⟩ := readable
  refine ⟨n, ?_⟩
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    have h1 := prepare_udp_ip_keeps_count udpRows hcnt hprep
    cases uis with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step
      obtain ⟨-, -, -, hset⟩ := step
      rw [← hset]; exact h1
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have h2 : (UdpRowsOf udp.fictionet_layer_udpmemoryMemoryInst).count set1.udp.udp.rows = ok n := by
        unfold iface.egress.InterfaceOf.send_udp_ip at hsend
        obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
        cases obuf with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq] at hsend
          obtain ⟨-, -, rfl, -⟩ := hsend; exact h1
        | some _ =>
          obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
          simp only [ok.injEq, Prod.mk.injEq] at hsend
          obtain ⟨-, -, rfl, -⟩ := hsend
          exact emit_udp_ip_keeps_count udpRows h1 hemit
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, hset⟩ := step; rw [← hset]; exact h2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    have h1 := prepare_udp_eth_keeps_count udpRows hcnt hprep
    cases ues with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step
      obtain ⟨-, -, -, hset⟩ := step
      rw [← hset]; exact h1
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have h2 : (UdpRowsOf udp.fictionet_layer_udpmemoryMemoryInst).count set1.udp.udp.rows = ok n := by
        unfold iface.egress.InterfaceOf.send_udp_eth at hsend
        obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
        cases obuf with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq] at hsend
          obtain ⟨-, -, rfl, -⟩ := hsend; exact h1
        | some _ =>
          obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
          simp only [ok.injEq, Prod.mk.injEq] at hsend
          obtain ⟨-, -, rfl, -⟩ := hsend
          exact emit_udp_eth_keeps_count udpRows h1 hemit
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, hset⟩ := step; rw [← hset]; exact h2)

/-- Every returned `InterfaceOf.udp_step` preserves `PrefixUdp` unconditionally
under `RowsLawful` (both `.Nothing` via `prefixUdp_of_prepare_none` and active
`went ≠ .Nothing` via `PrefixUdp.udp_step_active` + `udp_step_keeps_rows_count`). -/
theorem udp_step_keeps_prefixUdp
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ready.sockets.udp.count ready.sockets.udp.udp)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.sockets.udp.count after.sockets.udp.udp := by
  by_cases hquiet : went = .Nothing
  · subst hquiet
    rcases after with ⟨s, dev, set⟩
    obtain ⟨_, _, _, hprep, hset⟩ := udp_step_nothing_inv step
    rw [hset]
    exact prefixUdp_of_prepare_none udpRows live hprep
  · exact PrefixUdp.udp_step_active udpRows live
      (udp_step_keeps_rows_count udpRows live.readable step) hquiet step

/-- Wrapper around `UdpStepReplay.with_socket_live` that automatically
discharges `activeReadable` from `udp_step_keeps_rows_count` + `RowsLawful`. -/
theorem udpStepReplay_with_socket_live_of_rows
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {extra : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    {before : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {isIp due : Bool}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : ConcreteSocketsReady tcp udp ready)
    (replay : UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api extra isIp due before ready) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api (fun p => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) p ∧ extra p)
      isIp due before ready := by
  intro after went selected returned
  obtain ⟨control, joined, ops, matched, reached, kept⟩ := replay selected returned
  have sockets : ConcreteSocketsReady tcp udp after := by
    by_cases quiet : went = .Nothing
    · subst went
      rcases after with ⟨s, dev, set⟩
      obtain ⟨rfl, rfl, _, prepared, rfl⟩ := udp_step_nothing_inv returned
      exact prefixSockets_of_udp_prepare_none udpRows live prepared
    · exact PrefixSockets.udp_step_active udpRows live
        (udp_step_keeps_rows_count udpRows live.ready.readable returned) quiet returned
  exact ⟨control, joined, ops, matched, reached, ⟨matched.post_related, sockets⟩, kept⟩

end UdpRowsCount

#print axioms udp_step_keeps_rows_count
#print axioms udp_step_keeps_prefixUdp
#print axioms udpStepReplay_with_socket_live_of_rows

end StackGlue.Poll
