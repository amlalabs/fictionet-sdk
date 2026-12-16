import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame
import Batteries.Tactic.OpenPrivate

/-! # `prepare` on a table that holds datagrams queued from 0.0.0.0 -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

open private prepare_chose_none prepare_of_owed from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

/-- The fields of the SEND made from an outbound entry. -/
private theorem send_of_outbound {src dst : addresses.Address} {e : Entry} {len : Usize} {init : Bool}
    {port : U16} {check : SourceCheck} {tos : U8} {hop : Option U8} {df : fictionet_interface_datagrams.DfMode}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} (is_ : e = .Outbound port check tos hop df)
    (made : send_of src dst e len init = ok rq) :
    rq.source = src ∧ rq.destination = dst ∧ rq.protocol = PROTOCOL ∧ rq.tos = tos ∧ rq.hop_limit = hop ∧
      rq.df_mode = df ∧ rq.initializing = init := by
  subst is_
  unfold send_of at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  cases Library.ok_inj made
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Whose datagram is ready to go. -/
theorem bootstrapUdp_taken_of_ready {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u ready : UdpState}
    {entries : List BootstrapUdpTracked} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (table : BootstrapUdpTable mem n ready entries) (plain : UdpTxPlain mem ready)
    (phases : ∀ t : BootstrapUdpTracked, ∀ phase, t.InPhase mem ready phase ↔ t.InPhase mem u phase)
    (native : RetainedReady mem ready n unit) : BootstrapUdpTaken mem entries u ready unit := by
  obtain ⟨_, _, sock, met, pay, m, rest, src, init, rfl, _, read, view, _, add, made, _, case_⟩ := native.ready
  obtain ⟨port, check, tos, hop, df, entry⟩ := plain.outbound _ sock _ met pay read view m List.mem_cons_self
  obtain ⟨source, destination, protocol, tos_, hop_, df_, init_⟩ := send_of_outbound entry made
  rcases case_ with ⟨rfl, not_, _⟩ | ⟨rfl, rfl, boot, allowed, row, holder⟩
  · refine .inr ⟨init_, fun t here slot pos => ?_⟩
    obtain ⟨m', at_, is_⟩ := table.tracked t here sock _ met pay (by rw [slot]; exact read) view
    rw [pos] at at_
    obtain rfl := Option.some.inj at_
    have on := table.mode (.inl (List.ne_nil_of_mem here))
    have acquiring : ready.bootstrap.mode = .Acquiring := by
      have b := plain.mode
      unfold BootstrapMode.acquiring at on
      rw [b, Std.bind_ok] at on
      cases h : ready.bootstrap.mode <;> simp [h] at on ⊢
    have no := not_ _ plain.mode
    rw [acquiring, is_.entryEq] at no
    rcases is_.checkOf with c | c <;> rw [c] at no <;> simp [unspecOf, acquiringOf] at no
  · have check_ : check = .Unspecified := by rw [entry] at boot; cases check <;> simp [bootOf] at boot ⊢
    subst check_
    obtain ⟨t, here, slot, pos⟩ := table.complete _ sock _ met pay 0 m read view rfl
      ⟨_, _, _, _, _, entry, .inl rfl⟩
    obtain ⟨m', at_, is_⟩ := table.tracked t here sock _ met pay (by rw [slot]; exact read) view
    rw [pos] at at_
    obtain rfl := Option.some.inj at_
    have fields := is_.entryEq
    rw [entry] at fields
    injection fields with port' check' tos' hop' df'
    have all : core.num.U32.from_be_bytes t.occ.remote = core.num.U32.MAX := by
      rw [is_.localEq, is_.remoteEq] at row
      unfold bootSendOf bootstrapUdpZero at row
      simp only [Bool.and_eq_true, decide_eq_true_eq] at row
      exact row.2
    obtain ⟨j, other, acq⟩ := holder
    have may : t.MayGo mem u := ⟨(phases t .permitted).mp ⟨check'.symm, j, other, acq.row, by
      rw [acq.port_eq, entry]; exact port', acq.acquiring⟩, all⟩
    refine .inl ⟨t, here, pos, slot.symm, may, ?_, source.trans is_.localEq, destination.trans is_.remoteEq, protocol,
      tos_.trans tos', hop_.trans hop', df_.trans df', init_⟩
    have value := UScalar.add_equiv HEADER m.len
    rw [add] at value
    have inside := UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
    have octets := congrArg List.length is_.octetsEq
    rw [octetsOf, List.length_take, List.length_drop] at octets
    have whole : pay.val.length = pay.length := rfl
    simp only [UdpQueue.run] at inside
    have sum := value.2.1
    rw [UdpLayerSend.header_val] at sum
    omega

/-- `prepare` answered `unit`. Every record stays. -/
theorem bootstrapUdp_prepare_some {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {u ready : UdpState} {entries : List BootstrapUdpTracked} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u)
    (run : udpPrepare mem u now = ok (some unit, ready)) :
    (∃ s1, UdpPreparedHead mem n u s1 ready now unit) ∧ BootstrapUdpTaken mem entries u ready unit ∧
      BootstrapUdpTable mem n ready entries ∧ UdpTxPlain mem ready ∧
      ∀ t : BootstrapUdpTracked, ∀ phase, t.InPhase mem ready phase ↔ t.InPhase mem u phase := by
  obtain ⟨s1, prepared⟩ := udp_prepare_head_of_run (udpRowsOkOfLawful storage.rows) table.count plain.mode rfl
    (fun i sock _ read => table.views i sock read) run
  have state := prepared.state
  have frame : UdpPullFrame u ready := by
    have old := prepared.select.frame
    unfold UdpPullFrame at old ⊢
    rw [state, old]
  obtain ⟨table', plain', phases⟩ := bootstrapUdp_selected storage.rows table plain frame
    (by rw [state]; exact prepared.select.count) (by rw [state]; exact prepared.select.rows)
  exact ⟨⟨s1, prepared⟩, bootstrapUdp_taken_of_ready table' plain' phases prepared.ready, table', plain', phases⟩

/-- `prepare` answered nothing: a report is owed, no row may send, or the chosen first
datagram may not go and waits for `pull`. Every record stays. -/
theorem bootstrapUdp_prepare_none {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {u u' : UdpState} {entries : List BootstrapUdpTracked} {now : U64}
    (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u)
    (run : udpPrepare mem u now = ok (none, u')) :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' ∧ u'.chosen = core.num.Usize.MAX := by
  by_cases free : u.send_error = none
  · obtain ⟨s1, r, select⟩ := udp_select_run (udpRowsOkOfLawful storage.rows) table.count now
    obtain rfl := prepare_chose_none free select run
    have frame := select.frame
    obtain ⟨table', plain', _⟩ := bootstrapUdp_selected storage.rows table plain
      (u' := { s1 with chosen := core.num.Usize.MAX })
      (by unfold UdpPullFrame at frame ⊢; conv_lhs => rw [frame]) select.count select.rows
    exact ⟨table', plain', rfl⟩
  · obtain ⟨_, rfl⟩ := prepare_of_owed free run
    obtain ⟨table', plain', _⟩ := bootstrapUdp_selected storage.rows table plain
      (u' := { u with chosen := core.num.Usize.MAX }) (by unfold UdpPullFrame; rfl) table.count
      (fun i _ => .refl mem _ i)
    exact ⟨table', plain', rfl⟩

end StackGlue.Poll
