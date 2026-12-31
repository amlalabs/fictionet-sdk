import StackProofs.Acceptance.WholeStack
import RfcFormTcpUniqTags

/-! # A host that leaves a SYN with room in its queue of resets

TCP may leave a SYN when the resets that go before its answer have no room (`TcpBusy`). Resets that fit are no reason
(`room_no_reason_for_syn`), and a host that only listens has none at all (`leavesSyn_refuted`): both by the record alone. No
theorem carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace StackAccept

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

/-- Where all resets on record fit in the queue, only a segment that may owe one is left. -/
theorem room_no_reason_for_syn {o : Offsets} {s : Settings} {log : List TcpLayerTopJoin.TcpSettleEv} {b : CallsBelow Msg}
    {st : OwedState} (owes : owedState (TcpLayerTopJoin.project log) = some st)
    (room : st.replies.length + st.aborts.length ≤ s.tcp.resets.val)
    (none_ : ¬ MayOweReset (tcpHost o (s.after log)) s.tcpKey 0 tcpEndpointConfig (s.cookieKey.map o.cookie)
      (TcpLayerTopJoin.project log) b) : ¬ TcpBusy o s log b := by
  rintro ⟨-, may | ⟨_, first, ⟨same, -, sub, -⟩, full⟩⟩
  · exact none_ may
  · obtain rfl := Option.some.inj (owes.symm.trans same)
    have := sub.length_le
    omega

/-- The record of a program that listens on one port and did nothing else. -/
def listensOnly (nm : Nat) (w : Lookup.Awaits HostForm.Address) : List (CallsEv Msg) :=
  [.host (.conn nm ⟨none, some (.passive w), .entry (.user 0 (.openPassive w.address))⟩)]

variable {nm : Nat} {w : Lookup.Awaits HostForm.Address}

/-- Every reading has the one connection, in LISTEN. -/
theorem listensOnly_reads {Secret : Type} {cfgOf : Secret → HostForm.NamedConfig} {secret : Secret} {tol : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {cs : Nat → List (Inc Msg)}
    (reads : HostReads cfgOf secret tol cfg (toHostLog (listensOnly nm w)) cs cookies) :
    ∃ c, current (cs nm) (subLog nm (toHostLog (listensOnly nm w))).length =
      some (c, [.entry (.user 0 (.openPassive w.address))]) := by
  have sub : subLog nm (toHostLog (listensOnly nm w)) =
      [⟨none, some (.passive w), .entry (.user 0 (.openPassive w.address))⟩] := by simp [listensOnly, toHostLog, subLog]
  obtain ⟨c, one, -, carried, own⟩ := recReads_no_protocol (reads.1 nm (by simp [listensOnly, toHostLog, names]))
    (by rw [sub]; rfl)
  rw [sub] at own ⊢
  exact ⟨c, by rw [one]; simp [current, carried, own]⟩

/-- A SYN that the listener awaits owes no reset, when the device has room for a segment with data. -/
theorem listensOnly_owes_none {Secret : Type} {cfgOf : Secret → HostForm.NamedConfig} {secret : Secret} {tol : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {src dst : HostForm.Address} {seg : SegmentIn}
    (port : w.port = (parseHeader seg.bytes).dstPort) (address : w.address = none ∨ w.address = some dst)
    (ack : (parseHeader seg.bytes).flags.ack = false) (room : 32 < (cfgOf secret).host.mmsSAtOpen (addressVersion dst)) :
    ¬ MayOweReset cfgOf secret tol cfg cookies (listensOnly nm w) (.host (.segment src dst seg)) := by
  rintro ⟨cs, reads, why⟩
  obtain ⟨c, now⟩ := listensOnly_reads reads
  have all_ : ∀ n ∈ names (toHostLog (listensOnly nm w)), n = nm := by simp [listensOnly, toHostLog, names]
  have awaits : w ∈ (held cs (toHostLog (listensOnly nm w))).listening := by
    refine List.mem_flatMap.mpr ⟨nm, List.mem_singleton.mpr rfl, ?_⟩
    unfold recordAt HostForm.stateOf
    rw [now]
    simp only [awaitsAt, listensOnly, toHostLog, subLog, ↓reduceIte]
    exact List.mem_singleton.mpr rfl
  rcases why with ⟨-, none_⟩ | (⟨-, has, -⟩ | room' | ⟨_, n, _, _, -, -, -, -, named, now', -, -, active, -⟩) |
    ⟨-, n, named, c', evs, now', -, -, -, -, -, some_⟩
  · exact none_ w awaits ⟨port, address⟩
  · rw [ack] at has; cases has
  · obtain ⟨s, n, _, -, -, -, -, -, -, full⟩ := room'
    rw [noSendRoom, noSendRoom_mss_false, Bool.false_or, decide_eq_true_eq] at full
    unfold synHdrSize at full
    split at full <;> omega
  · obtain rfl := all_ n named
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
    cases active
  · obtain rfl := all_ n named
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
    rcases some_ with ⟨-, has⟩ | closing | timer | ⟨given | unanswered, -⟩ | ⟨closing, -⟩ | ⟨waits, -⟩
    · rw [ack] at has; cases has
    · cases closing
    · cases timer
    · cases given
    · exact absurd unanswered (by decide : ¬ 2 ≤ 0)
    · cases closing
    · cases waits

/-- **A host that only listens and leaves a SYN for its port is refused**: no reset is owed, so none is in the way. -/
theorem leavesSyn_refuted {o : Offsets} {s : Settings} {src dst : HostForm.Address} {seg : SegmentIn}
    (port : w.port = (parseHeader seg.bytes).dstPort) (address : w.address = none ∨ w.address = some dst)
    (ack : (parseHeader seg.bytes).flags.ack = false)
    (room : 32 < (tcpHost o s s.tcpKey).host.mmsSAtOpen (addressVersion dst)) :
    ¬ TcpBusy o s ((listensOnly nm w).map .base) (.host (.segment src dst seg)) :=
  room_no_reason_for_syn (st := .empty) rfl (Nat.zero_le _) (listensOnly_owes_none port address ack room)

end StackAccept
