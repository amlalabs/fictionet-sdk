import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateIp
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateQueues
import StackProofs.Top.Glue.PollUdpRetryOperations

/-! # What egress does with a late entry, on both media

UDP does not ask the host again: an entry marked `.Held` goes to IP when it fits. IP has
the last word. Nothing is written to the device. An IPv4 source, the unspecified one
and an IPv6 source the link does not test are refused, and the socket is owed the report. An
IPv6 source the link still tests is put off: the datagram stays first on its row, so nothing
behind it on that row goes either. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Layer

variable {UM U P Rows Addr : Type}
local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- For an entry marked `.Held` the native test before a send is the size alone. -/
theorem udpSendable_held {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {u : Udp}
    {m : fictionet_layer_udp.Meta} (held : UdpHeldEntry m) :
    fictionet_layer_udp.Udp.sendable mem u m =
      fictionet_layer_udp.fits_family m.remote m.len u.size4_max u.size6_max := by
  obtain ⟨_, _, _, _, entry⟩ := held.entry
  unfold fictionet_layer_udp.Udp.sendable
  simp only [entry, Std.bind_ok, ↓reduceIte]

/-- A SEND `prepare` answers that is no address acquisition is the first datagram of the
chosen row, from the address it names, or from the interface's when that is zero. -/
theorem udpPrepare_chosen {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {u ready : Udp} {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (ran : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
      ok (some unit, ready)) (plain : unit.requested.initializing = false) :
    ∃ m, fictionet_layer_udp.Udp.first mem ready ready.chosen = ok (some m) ∧
      fictionet_layer_udp.resolved m.local u.source4 u.source6 = ok unit.requested.source ∧
      unit.requested.destination = m.remote ∧ unit.requested.protocol = fictionet_layer_udp.PROTOCOL ∧
      fictionet_layer_udp.Udp.sendable mem u m = ok true ∧
      ready = { u with rows := ready.rows, chosen := ready.chosen, deferred_at := ready.deferred_at } := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at ran
  cases owed : u.send_error with
  | some _ => simp only [owed] at ran; cases (Library.ok_pair_inj ran).1
  | none =>
    simp only [owed] at ran
    obtain ⟨⟨u1, slot⟩, select, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have fields := (udpSelectSender_rows storage.rows select).fields
    cases slot with
    | none => cases (Library.ok_pair_inj ran).1
    | some at_ =>
      obtain ⟨head, first, ran⟩ := Library.bind_ok_inv ran
      cases head with
      | none => cases (Library.ok_pair_inj ran).1
      | some m =>
        obtain ⟨_, kind, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · rename_i special
          unfold fictionet_layer_udp.Udp.prepare_unspecified at ran
          obtain ⟨_, boots, ran⟩ := Library.bind_ok_inv ran
          split at ran
          · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, sent, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨isUnit, _⟩ := Library.ok_pair_inj ran
            obtain rfl := Option.some.inj isUnit
            unfold fictionet_layer_udp.send_of at sent
            cases entry : m.entry with
            | Datagram =>
              unfold fictionet_layer_udp.unspecified_source at kind
              simp only [entry, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at kind
              rw [← Library.ok_inj kind] at special; cases special
            | Outbound =>
              simp only [entry] at sent
              obtain ⟨_, _, sent⟩ := Library.bind_ok_inv sent
              rw [← Library.ok_inj sent] at plain; cases plain
          · cases (Library.ok_pair_inj ran).1
        · obtain ⟨b1, sendable, ran⟩ := Library.bind_ok_inv ran
          split at ran
          · rename_i yes
            obtain ⟨source, resolves, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨is_, sent, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨isUnit, isReady⟩ := Library.ok_pair_inj ran
            obtain rfl := Option.some.inj isUnit
            subst isReady
            have s4 : u1.source4 = u.source4 := by rw [fields]
            have s6 : u1.source6 = u.source6 := by rw [fields]
            have shape : is_.source = source ∧ is_.destination = m.remote ∧ is_.protocol = fictionet_layer_udp.PROTOCOL := by
              unfold fictionet_layer_udp.send_of at sent
              split at sent <;> (obtain ⟨_, _, sent⟩ := Library.bind_ok_inv sent; rw [← Library.ok_inj sent]; exact ⟨rfl, rfl, rfl⟩)
            refine ⟨m, first, ?_, shape.2.1, shape.2.2, ?_, ?_⟩
            · rw [← s4, ← s6]; exact resolves.trans (congrArg ok shape.1.symm)
            · have same_ : fictionet_layer_udp.Udp.sendable mem u m = fictionet_layer_udp.Udp.sendable mem u1 m := by
                rw [fields]; rfl
              rw [same_, sendable, yes]
            · have chose := congrArg (fun s : Udp => ({ s with chosen := at_ } : Udp)) fields
              simp only [owed] at chose
              exact chose
          · cases (Library.ok_pair_inj ran).1

/-- The refused datagram left its row, and the report is owed to that row. -/
theorem udpUnsent_exact {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {ready after : Udp} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (ran : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem ready now why =
      ok after) :
    after.send_error = some why ∧ after.send_error_at = ready.chosen ∧
      ∃ dropped, fictionet_layer_udp.Udp.refuse mem { ready with chosen := core.num.Usize.MAX } ready.chosen =
        ok dropped ∧ after.rows = dropped.rows := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at ran
  obtain ⟨dropped, refused, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rw [← Library.ok_inj ran]
  exact ⟨rfl, rfl, dropped, refused, rfl⟩

/-- The datagram that was put off is where it was. Only deferral marks are written. -/
theorem udpDeferred_exact {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {ready after : Udp} {now : U64}
    (ran : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem ready now =
      ok after) :
    after.send_error = ready.send_error ∧ UdpSameQueues mem ready.rows after.rows := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    fictionet_layer_udp.Udp.deferred_chosen at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨⟨o, back⟩, row, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨mid, wrote, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    have step : UdpSameQueues mem ready.rows mid := by
      have one := UdpSameQueues.write storage.rows row true
      cases o <;> (cases Library.ok_inj wrote; exact one)
    split at ran <;> (cases Library.ok_inj ran; exact ⟨rfl, step⟩)
  · cases Library.ok_inj ran; exact ⟨rfl, .refl mem _⟩

end Layer

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp

/-- One native UDP step whose chosen SEND names a source IP does not send from: it
answers `.Retry` and the device is as it was. -/
inductive UdpStepNoSource (udp : sockets.UdpMemory UM UE U P Rows Addr) (s s' : iface.InterfaceOf R MB)
    (set set' : Socks) (ready : fictionet_layer_udp.Udp UM U P Rows Addr)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop
  /-- IP refused it. Neither IP nor Link changed. -/
  | refused
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        (memOf udp) ready s.stack.last_now .Arguments = ok set'.udp.udp)
      (stack : s' = { s with stack := { s.stack with turn := .First } }) :
      UdpStepNoSource udp s s' set set' ready unit
  /-- IP has no answer yet, for an IPv6 source. It recorded its wake. -/
  | putOff {a d : Std.Array U8 16#usize} (source : unit.requested.source = .V6 a)
      (destination : unit.requested.destination = .V6 d) (named : core.num.U128.from_be_bytes a ≠ 0#u128)
      (deferred : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        (memOf udp) ready s.stack.last_now = ok set'.udp.udp)
      (want : (StackDriven.Prepare.ipLayer R MB).want s.stack.ip s.stack.last_now unit.requested = ok s'.stack.ip)
      (stack : s' = { s with stack := { s.stack with ip := s'.stack.ip, turn := .First } }) :
      UdpStepNoSource udp s s' set set' ready unit

/-- The header answer of such a SEND, in the two ways egress asks for it. -/
private theorem no_source_header {s : Stack R MB} {req : fictionet_interface_datagrams.IpSend U32 Unit}
    {r : layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal}
    (ran : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem R MB) s.ip.host { req with options := () } = ok r)
    (none_ : IpNotSource (StackEffect.Tx.ipMem R MB) s.ip.host req.source) (plain : req.initializing = false) :
    r = .Never .Arguments ∨
      r = .Later ∧ ∃ a d, req.source = .V6 a ∧ req.destination = .V6 d ∧ core.num.U128.from_be_bytes a ≠ 0#u128 :=
  ipHeaderFor_not_source ran none_ plain

private theorem udpStep_no_source_retries {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went} {ready : fictionet_layer_udp.Udp UM U P Rows Addr}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (went, s', dev', set'))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare (memOf udp)
      set.udp.udp s.stack.last_now = ok (some unit, ready)) (plain : unit.requested.initializing = false)
    (none_ : IpNotSource (StackEffect.Tx.ipMem R MB) s.stack.ip.host unit.requested.source) : went = .Retry := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, s1, u1⟩, prep, step⟩ := Library.bind_ok_inv step
    unfold tx.Stack.prepare_udp_ip at prep
    rw [prepared, Std.bind_ok] at prep
    simp only [Std.uncurry_apply_pair] at prep step
    obtain ⟨answer, header, prep⟩ := Library.bind_ok_inv prep
    have kind : (∀ h, answer ≠ .Now h) := by
      unfold tx.Stack.tx_ip_header at header
      obtain ⟨carried, _, header⟩ := Library.bind_ok_inv header
      obtain ⟨r, header_, header⟩ := Library.bind_ok_inv header
      have is_ : r = .Never .Arguments ∨ r = .Later := (no_source_header header_ none_ plain).imp id And.left
      intro h now
      rcases is_ with rfl | rfl <;> cases carried <;>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at header <;>
        (rw [now] at header; cases Library.ok_inj header)
    cases answer with
    | Now h => exact absurd rfl (kind h)
    | Later | Never =>
      obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
      first
        | (cases Library.ok_inj prep; cases Library.ok_inj step; rfl)
        | (obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
           cases Library.ok_inj prep; cases Library.ok_inj step; rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, s1, u1⟩, prep, step⟩ := Library.bind_ok_inv step
    unfold tx.Stack.prepare_udp_eth at prep
    rw [prepared, Std.bind_ok] at prep
    simp only [Std.uncurry_apply_pair] at prep step
    unfold tx.Stack.prepare_udp_eth_unit at prep
    obtain ⟨⟨answer, ip⟩, header, prep⟩ := Library.bind_ok_inv prep
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
    obtain ⟨r, header_, header⟩ := Library.bind_ok_inv header
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj header
    rcases no_source_header (s := s.stack) (req := unit.requested) header_ none_ plain with rfl | ⟨rfl, _⟩ <;>
      simp only [Std.uncurry_apply_pair] at prep <;> obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep <;>
      first
        | (cases Library.ok_inj prep; cases Library.ok_inj step; rfl)
        | (obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
           cases Library.ok_inj prep; cases Library.ok_inj step; rfl)

/-- The step of such a SEND: the retry, one way or the other. -/
theorem udpStep_no_source {isIp : Bool} {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went} {ready : fictionet_layer_udp.Udp UM U P Rows Addr}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (went, s', dev', set'))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare (memOf udp)
      set.udp.udp s.stack.last_now = ok (some unit, ready)) (plain : unit.requested.initializing = false)
    (none_ : IpNotSource (StackEffect.Tx.ipMem R MB) s.stack.ip.host unit.requested.source) :
    went = .Retry ∧ dev' = dev ∧ set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
      UdpStepNoSource udp s s' set set' ready unit := by
  obtain rfl := udpStep_no_source_retries step prepared plain none_
  have known : ∀ {r}, (StackDriven.Prepare.ipLayer R MB).header s.stack.ip unit.requested = ok (r, s.stack.ip) →
      r = .Never .Arguments ∨ r = .Later ∧ ∃ a d, unit.requested.source = .V6 a ∧ unit.requested.destination = .V6 d ∧
        core.num.U128.from_be_bytes a ≠ 0#u128 := by
    intro r header
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (StackEffect.Tx.ipMem R MB) s.stack.ip unit.requested = _ at header
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
    obtain ⟨_, header_, header⟩ := Library.bind_ok_inv header
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj header
    exact ipHeaderFor_not_source header_ none_ plain
  have one : ∀ {u r}, (StackGlue.udpLayer (memOf udp)).prepare set.udp.udp s.stack.last_now = ok (some u, r) →
      u = unit ∧ r = ready := fun h => by
    obtain ⟨a, b⟩ := Library.ok_pair_inj (h.symm.trans prepared)
    exact ⟨Option.some.inj a, b⟩
  cases udp_step_retry_operations isIp driver tcp udp step with
  | ipWait _ _ _ _ was header want deferred _ devWrite _ stateWrite socketsWrite =>
    obtain ⟨rfl, rfl⟩ := one was
    rcases known header with h | ⟨_, a, d, source, destination, named⟩
    · cases h
    subst stateWrite socketsWrite
    exact ⟨rfl, devWrite, rfl, .putOff source destination named deferred want rfl⟩
  | ipRefused _ _ _ _ was header unsent _ devWrite _ stateWrite socketsWrite =>
    obtain ⟨rfl, rfl⟩ := one was
    rcases known header with h | ⟨h, _⟩ <;> cases h
    subst stateWrite socketsWrite
    exact ⟨rfl, devWrite, rfl, .refused unsent rfl⟩
  | bareDisabled _ _ _ _ _ was header | ethLinkWait _ _ _ _ _ _ _ _ was header
  | ethLinkRefused _ _ _ _ _ _ _ was header =>
    obtain ⟨rfl, rfl⟩ := one was
    rcases known header with h | ⟨h, _⟩ <;> cases h

end StackGlue.Poll
