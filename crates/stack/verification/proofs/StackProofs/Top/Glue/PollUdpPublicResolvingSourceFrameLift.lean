import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftChecks
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative
import UdpLayer.Top.RowsOk

/-! # The public source history over native steps that write nothing it reads

`UdpSourceFrame` is the widest such step: the rows may change how many datagrams wait,
and the UDP state its deferral time, its sender selection and the `TooBig` it
holds. Queues, checks, lookups, ports, the owed report and the host fields are the
same, and so is the history (`PublicSourceState.framed`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Frame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

structure UdpSourceFrame (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u u' : UdpState) : Prop where
  fields : u' = { u with
    rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen, too_big := u'.too_big }
  count : (uRowsFl mem).count u'.rows = (uRowsFl mem).count u.rows
  rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i

theorem UdpRowsExtEq.sourceFrame {mem : memory.Memory UM U P Rows Addr} {u u' : UdpState}
    (same_ : UdpRowsExtEq mem u u') (n : Usize) : UdpSourceFrame mem n u u' := by
  refine ⟨by rw [same_.sameFields], same_.countEq, fun i _ => ⟨fun none => (same_.rowEq i).trans none,
    fun sock read => ⟨sock.waiting, (same_.rowEq i).trans read⟩⟩⟩

theorem UdpSourceFrame.checks {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsFl mem)) {n : Usize}
    {u u' : UdpState} (frame : UdpSourceFrame mem n u u') (count : (uRowsFl mem).count u.rows = ok n) :
    UdpRowChecksKept mem u u' := by
  refine ⟨by rw [frame.fields]; rfl, by rw [frame.fields], fun i sock' read => ?_⟩
  have inside := laws.inside (frame.count.trans count) read
  obtain ⟨o, _, access⟩ := laws.law.agree u.rows i
  cases o with
  | none => cases Library.ok_inj (((frame.rows i inside).1 access.row).symm.trans read)
  | some old =>
    obtain ⟨d, now⟩ := (frame.rows i inside).2 old access.row
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact ⟨old, access.row, rfl, rfl, rfl, rfl⟩

theorem PublicSourceState.framed {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsFl mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (frame : UdpSourceFrame mem n u u') :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged entries refusal := by
  have count := frame.count.trans st.body.count
  have selected := st.body.with_selection (deferredAt := u'.deferred_at) (turn := u'.turn)
    (chosen := u'.chosen) laws count frame.rows
  have body : PublicSourceBody mem (cfgWithLive c₀ q.live) u' q.res (publicUdpPortHistory h) n tagged
      entries refusal := by
    rw [frame.fields]; exact { selected with }
  have error : u'.send_error = u.send_error := by rw [frame.fields]
  have checks := (udpTableChecks_native_iff body.config body.bootstrapMode).mpr
    (((udpTableChecks_native_iff st.body.config st.body.bootstrapMode).mp st.checks).kept (frame.checks laws st.body.count))
  exact st.moved body error (.refl _) checks

end Frame

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What the sockets say of the sources, in native fields, with no configuration. -/
theorem PublicSourceHistory.OnRows.native_checks {history : PublicSourceHistory} {set : Sockets}
    (initial : history.OnRows udp c₀ facts₀ n set) :
    (udpRowsOf udp).count set.udp.udp.rows = ok n ∧
    UdpTableChecksNative (udpMemOf udp) set.udp.udp ∧
    ∀ e ∈ history.entries, e.check? = none ∨ ∃ sc, e.check? = some sc ∧
      UdpSourceNative (udpMemOf udp).AddressListInst (udpSourceHost set.udp.udp) e.occ sc := by
  obtain ⟨_, q, tagged, st⟩ := initial
  refine ⟨st.body.count, (udpTableChecks_native_iff st.body.config st.body.bootstrapMode).mp st.checks, fun e he => ?_⟩
  have phase := st.body.queuedPhase e he
  cases carried : e.check? with
  | none => exact .inl rfl
  | some sc => exact .inr ⟨sc, rfl, PublicSourceEntry.QueuedPhase.native st.body.config phase sc carried⟩

#print axioms PublicSourceHistory.OnRows.native_checks

end StackGlue.Poll
