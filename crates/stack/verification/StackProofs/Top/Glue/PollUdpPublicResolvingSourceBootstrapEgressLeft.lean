import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressUnsent

/-! # The chosen datagram left, was refused, or was put off

`emit` and `unsent` take the chosen row's first entry, whoever queued it. The records of
that row move up one place. A deferral takes nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The interface's source is of the family the entry asked in. -/
private theorem resolved_family {l src r : addresses.Address} {s4 : U32} {s6 : U128}
    (sourced : resolved l s4 s6 = ok src) : same_family src r = same_family l r := by
  cases l with
  | V4 a =>
    simp only [resolved, lift, Std.bind_ok] at sourced
    split at sourced
    · simp only [addresses.Address.v4, lift, Std.bind_ok] at sourced
      rw [← Library.ok_inj sourced]; cases r <;> rfl
    · rw [← Library.ok_inj sourced]
  | V6 a =>
    simp only [resolved, lift, Std.bind_ok] at sourced
    split at sourced
    · simp only [addresses.Address.v6, lift, Std.bind_ok] at sourced
      rw [← Library.ok_inj sourced]; cases r <;> rfl
    · rw [← Library.ok_inj sourced]

/-- `emit` after `prepare`, with a buffer of the length asked for. -/
theorem bootstrapUdp_emit {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {u ready u' : UdpState} {entries : List BootstrapUdpTracked} {later : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {out wire : Slice U8}
    (table : BootstrapUdpTable mem n ready entries)
    (plain : UdpTxPlain mem ready) (native : RetainedReady mem ready n unit) (size : out.length = unit.len.val)
    (run : udpEmit mem ready later out = ok (u', wire)) :
    (∃ d addrs, SameIp unit.requested.source unit.requested.destination addrs ∧
        UdpHeadEmitted mem ready u' d addrs wire ∧
        ∀ t, BootstrapUdpPrepared mem entries u ready unit t → d = t.datagram) ∧
      BootstrapUdpTable mem n u' (bootstrapUdpPopped ready.chosen entries) ∧ UdpTxPlain mem u' := by
  obtain ⟨_, _, sock, met, pay, m, rest, src, init, rfl, _, read, view, _, _, made, _, case_⟩ := native.ready
  obtain ⟨port, check, tos, hop, df, entry⟩ := plain.outbound _ sock _ met pay read view m List.mem_cons_self
  have family := table.families _ sock _ met pay read view m List.mem_cons_self
  obtain ⟨source, destination⟩ := send_of_addresses made
  have family' : same_family src m.remote = ok true := by
    rcases case_ with ⟨_, _, sourced⟩ | ⟨_, rfl, _⟩
    · exact (resolved_family sourced).trans family
    · exact family
  obtain ⟨addrs, sameIp⟩ := sameIp_of_family family'
  rw [← source, ← destination] at sameIp
  have wait : ∀ a, m.remote = .V4 a → sock.wait_v6 = .None := by
    intro a v4
    by_contra some_
    obtain ⟨m', o, at_, v6⟩ := plain.waits _ sock _ met pay read view some_
    obtain rfl := Option.some.inj at_
    rw [v4] at v6; cases v6
  obtain ⟨_, _, ran, emitted⟩ := udp_emit_head (now := later) storage.rows table.count plain.mode rfl native.ready read
    view entry wait sameIp size
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans ran)
  obtain ⟨tx', written, view'⟩ := emitted.written read view
  refine ⟨⟨_, addrs, sameIp, emitted, fun t is_ => ?_⟩, ?_⟩
  · obtain ⟨m', at_, e⟩ := table.tracked t is_.queued sock _ met pay (by rw [← is_.chosen]; exact read) view
    rw [is_.head] at at_
    obtain rfl := Option.some.inj at_
    have fields := e.entryEq
    rw [entry] at fields
    injection fields with port'
    unfold BootstrapUdpTracked.datagram
    rw [port', e.portEq, e.octetsEq]
  · exact bootstrapUdp_left table plain (new := { sock with tx := tx', wait_v6 := .None }) emitted.count read
      written.written emitted.other (by rw [emitted.frame]) ⟨rfl, rfl, rfl, rfl⟩ (table.checks _ sock read) rfl view view'
      (udpMetas_settled_refl rest)

/-- IP or Link said the SEND can never go. Its report is owed, not handed up. -/
theorem bootstrapUdp_unsent {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {ready u' : UdpState} {entries : List BootstrapUdpTracked} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal} (table : BootstrapUdpTable mem n ready entries)
    (plain : UdpTxPlain mem ready) (native : RetainedReady mem ready n unit)
    (run : udpUnsent mem ready now why = ok u') :
    UdpHeadUnsent mem ready u' why ∧
      BootstrapUdpTable mem n u' (bootstrapUdpPopped ready.chosen entries) ∧ UdpTxPlain mem u' := by
  obtain ⟨_, _, sock, met, pay, m, rest, _, _, rfl, _, read, view, _⟩ := native.ready
  have left := udp_unsent_head_of_run (udpRowsOkOfLawful storage.rows) read view run
  obtain ⟨tx', written, view'⟩ := left.written read view
  exact ⟨left, bootstrapUdp_left table plain (new := { sock with tx := tx', wait_v6 := .None }) left.count read
    written.written left.other (by rw [left.frame]) ⟨rfl, rfl, rfl, rfl⟩ (table.checks _ sock read) rfl view view'
    (udpMetas_settled_refl rest)⟩

/-- IP or Link has to wait. The same datagram stays first on its row. -/
theorem bootstrapUdp_deferred {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {ready marked u' : UdpState} {entries : List BootstrapUdpTracked} {now : U64} {token : Option U128}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (table : BootstrapUdpTable mem n ready entries) (plain : UdpTxPlain mem ready)
    (native : RetainedReady mem ready n unit)
    (v6 : ∀ hop, token = some hop → ∃ address, unit.requested.destination = .V6 address)
    (recorded : (match (generalizing := false) token with | none => ok ready | some hop => udpWaitingV6 mem ready hop) = ok marked)
    (run : udpDeferred mem marked now = ok u') :
    UdpHeadDeferred mem ready u' token ∧ BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨_, _, sock, met, pay, m, rest, src, _, rfl, inside, read, view, _, _, made, _⟩ := native.ready
  have live : sock.tx.len ≠ 0#usize := fun empty => by
    have := view.len; rw [empty] at this; simp at this
  have destination := (send_of_addresses made).2
  cases token with
  | none =>
    obtain rfl := Library.ok_inj recorded
    obtain ⟨frame, count, rows, put⟩ := udp_deferred_kept laws table.count inside read run
    obtain ⟨table', plain', _⟩ := bootstrapUdp_selected storage.rows table plain frame count rows
    exact ⟨put, table', plain'⟩
  | some hop =>
    obtain ⟨address, v6'⟩ := v6 hop rfl
    have written := udp_waiting_written laws read live recorded
    have chosen : marked.chosen = ready.chosen := by rw [written.fields]
    have boot : marked.bootstrap = ready.bootstrap := by rw [written.fields]
    have kept : UdpRowsSettled mem ready.rows marked.rows := by
      refine ⟨written.count, fun i h => ?_, fun i old h => ?_⟩
      · exact (written.other i fun e => by subst e; cases Library.ok_inj (h.symm.trans read)).trans h
      · by_cases here : i = ready.chosen
        · subst here
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans h))
          exact ⟨_, written.written, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩
        · exact ⟨old, (written.other i here).trans h, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v =>
            ⟨es, met, v, udpMetas_settled_refl es⟩⟩
    have table₁ := table.settled storage.rows kept boot
    have plain₁ := plain.settled storage.rows table.views kept boot fun i old new was now some_ => by
      by_cases here : i = ready.chosen
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
        refine .inr fun es met' pay' v => ?_
        obtain ⟨rfl, _⟩ := udpTxView_unique view v
        exact ⟨m, address, rfl, destination.symm.trans v6'⟩
      · obtain rfl := Option.some.inj (Library.ok_inj (((written.other i here).trans was).symm.trans now))
        exact .inl some_
    have readM := written.written
    rw [← chosen] at readM
    obtain ⟨frame, count, rows, put⟩ := udp_deferred_kept laws table₁.count (by rw [chosen]; exact inside) readM run
    obtain ⟨table', plain', _⟩ := bootstrapUdp_selected storage.rows table₁ plain₁ frame count rows
    exact ⟨.after_waiting written put, table', plain'⟩

end StackGlue.Poll
