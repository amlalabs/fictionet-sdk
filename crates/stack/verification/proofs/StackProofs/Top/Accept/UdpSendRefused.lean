import StackProofs.Top.Accept.UdpSendNames
import StackProofs.Top.Accept.UdpSendSizes
import StackProofs.Top.Accept.WayOfSend
import StackProofs.Top.Glue.UdpEndsNow

/-! # Why a datagram may not go now

Each refusal of `ends_now`, which the three SENDs of a UDP socket ask, has a reason of `DatagramRefused`
(`datagramRefused_of_ends_now`). Want of room is the queue's own, and is not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc (toAddress)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r r' : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize} {why : sockets.udp.UdpSendError}

/-- The source found may not go, or has no way. -/
private theorem refused_of_ends (stands : StandsWith o s n before m g r) (valid : AddressesHeld before.ifaceState.cx)
    (minted : handle.tag ≠ 0#u64) (log : r'.ipLog = m.ipLog)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    {ends : addresses.Address × SourceCheck}
    (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row to_ len = ok (.Ok ends))
    (refused : udpMayGo before.ifaceState.stack row.bootstrap to_.remote.address ends = ok false) :
    DatagramRefused s r' g before.ifaceState.cx.asked before.ifaceState.stack.last_now.val handle len.val to_
      .Unaddressable := by
  obtain ⟨source, check⟩ := ends
  have address := (udp_row_names stands minted selected.selected read).1
  have taken := udpSendEnds_taken found
  obtain ⟨_, _, _, state⟩ := stands.reached.udp.carrier.rows
  obtain ⟨-, -, family, -, given, sourced, from_⟩ := udpSplitEnds_source taken
  have why : ((toAddress source).zero = true ∨ ¬ IpHas before.ifaceState.stack.ip source) ∨
      udpStackHolds before.ifaceState.stack source = true ∧
        Stack.reaches p.link.mem p.ip.mem before.ifaceState.stack source to_.remote.address = ok false :=
    (udpMayGo_refused refused).elim (fun check_ => .inl (.inl (unspecified_iff.mp (unspecified_check
      (udpSendEnds_of_run (state.checks slot row read) state.sources taken) check_).2)))
      (Or.imp_left (Or.imp_right holdsSource_reads))
  rcases why with away | ⟨holds, none_⟩
  case inr =>
    exact .noRoute source (asks_of_ends stands valid minted log selected read found (.inr holds))
      ((hop_iff_reaches stands.reached stands.holds log (sameFamily_iff.mp family)).imp fun _ is => is.imp_right fun same has =>
        Bool.false_ne_true (Library.ok_inj (none_.symm.trans ((stands.reached.reaches_eq _ _).trans (congrArg ok (same.mp has))))))
  have named (at_ : to_.local = some source ∨ g.bound handle = some source) :
      DatagramRefused s r' g before.ifaceState.cx.asked before.ifaceState.stack.last_now.val handle len.val to_ .Unaddressable := by
    refine .source source at_ (.inr (away.imp unspecified_iff.mpr fun missing => ?_))
    rw [ipHas_iff stands.reached stands.holds log, not_and_not_right] at missing
    exact (Classical.em _).elim (fun held => .inr (missing held)) .inl
  cases sourced with
  | named own =>
    cases from_ with
    | inCall asked => exact named (.inl (udpNamed_some asked))
    | bound _ at_ => exact named (.inr (address.symm.trans at_))
    | wildcard asked at_ => simp [udpSourceLeft, show udpNamed to_ = none from asked, at_] at own
  | nothing _ picked => exact .noSource (noSource_of_none stands.reached valid stands.holds log picked)
  | chosen _ picked =>
    cases from_ with
    | bound asked | wildcard asked => cases asked
    | inCall asked =>
      obtain rfl := Option.some.inj asked
      exact (away.elim (fun zero => nomatch zero.symm.trans picked.nonzero)
        (· (ipHas_of_picked stands.reached picked))).elim

theorem datagramRefused_of_ends_now (stands : StandsWith o s n before m g r)
    (valid : AddressesHeld before.ifaceState.cx) (minted : handle.tag ≠ 0#u64) (log : r'.ipLog = m.ipLog)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (now : UdpEndsNow p.udp before.sockets.udp before.ifaceState.stack slot entry.df_mode to_ len (.Err why)) :
    DatagramRefused s r' g before.ifaceState.cx.asked before.ifaceState.stack.last_now.val handle len.val to_ why := by
  cases now with
  | noRow _ missing => exact (udp_row_there stands.reached selected.selected missing).elim
  | source read found refused =>
    exact refused_of_ends stands valid minted log selected read found refused
  | ends read refused =>
    obtain ⟨address, port⟩ := udp_row_names stands minted selected.selected read
    obtain ⟨limits, found, refused⟩ := Library.bind_ok_inv refused
    obtain ⟨asked, sourced, refused⟩ := udpEndsFrom_inv refused
    have remote := sourced.remote
    cases ends_of_refused refused with
    | unbound none_ =>
      refine .unbound ?_
      cases bound : g.port handle with
      | none => rfl
      | some at_ =>
        rw [bound] at port
        exact (stands.names.nonzero _ _ _ bound (port.symm.trans none_)).elim
    | remote none_ =>
      rw [remote] at none_
      exact .remote (none_.imp_left fun no => not_not.mp (mt remoteGiven_iff.mpr no))
    | disabled off =>
      rw [remote] at off
      obtain ⟨six, small⟩ := narrow_of_disabled stands.reached stands.holds (limits_to_found found) off
      exact .narrow six small
    | large enabled over =>
      rw [remote] at enabled over
      rcases large_of_limits stands.reached stands.holds log (limits_to_found found) enabled over with
        ⟨leaves, more⟩ | ⟨leaves, asks, less⟩ | ⟨stays, more⟩
      · exact .large leaves more
      · have options := (stands.program.udp handle entry (udpNamed_of_selected minted selected)).options
        exact .whole (by rw [options]; exact asks) leaves to_.remote.address (less _)
      · exact .toItself stays more
    | @source a named other =>
      rw [remote, sameFamily_iff] at other
      refine .source a ?_ (.inl other)
      cases sourced with
      | named | nothing => exact named.imp udpNamed_some fun ⟨_, at_⟩ => address.symm.trans at_
      | chosen _ picked =>
        obtain is_ | ⟨no, _⟩ := named
        · obtain rfl := Option.some.inj is_
          exact (other (family_of_picked picked)).elim
        · cases no

/-- It is never for want of room. -/
theorem ends_now_room {mode : fictionet_interface_datagrams.DfMode}
    (now : UdpEndsNow p.udp before.sockets.udp before.ifaceState.stack slot mode to_ len (.Err why)) :
    why ≠ .WouldBlock := by
  cases now with
  | noRow | source => exact nofun
  | ends _ refused =>
    obtain ⟨_, -, refused⟩ := Library.bind_ok_inv refused
    obtain ⟨_, -, refused⟩ := udpEndsFrom_inv refused
    cases ends_of_refused refused <;> exact nofun

/-- And so may not a longer one, unless it was for want of room. -/
theorem DatagramRefused.longer {addressing : iface.Addressing} {clock short long : Nat}
    (refused : DatagramRefused s r g addressing clock handle short to_ why) (le : short ≤ long)
    (room : why ≠ .WouldBlock) :
    DatagramRefused s r g addressing clock handle long to_ why := by
  cases refused with
  | handle a => exact .handle a
  | unbound a => exact .unbound a
  | remote a => exact .remote a
  | source a named bad => exact .source a named bad
  | noSource a => exact .noSource a
  | options a b => exact .options a b
  | narrow a b => exact .narrow a b
  | noRoute a chosen none_ => exact .noRoute a chosen none_
  | large leaves more => exact .large leaves (by omega)
  | toItself stays more =>
    exact .toItself stays (more.imp (fun ⟨st, now, more⟩ => ⟨st, now, Nat.lt_of_lt_of_le more (Nat.add_le_add_left le _)⟩) (by omega))
  | whole asked leaves from_ less =>
    obtain ⟨st, runs, less⟩ := less
    exact .whole asked leaves from_ ⟨st, runs, Nat.lt_of_lt_of_le less (Nat.add_le_add_left le _)⟩
  | never longer => exact .never (by omega)
  | full => exact (room rfl).elim

/-- And so for each refusal of a SEND that names its remote: the options count with the data. -/
theorem datagramRefused_of_refused (stands : StandsWith o s n before m g r)
    (valid : AddressesHeld before.ifaceState.cx) (minted : handle.tag ≠ 0#u64) (log : r'.ipLog = m.ipLog)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (refused : UdpSendRefused p.udp before.sockets.udp before.ifaceState.stack slot entry to_ len why) :
    DatagramRefused s r' g before.ifaceState.cx.asked before.ifaceState.stack.last_now.val handle
      ((g.optionsNow handle).length + len.val) to_ why := by
  cases refused with
  | ends _ now =>
    exact (datagramRefused_of_ends_now stands valid minted log selected now).longer
      (udpWhole_le stands.reached stands.program minted selected _) (ends_now_room now)
  | options stay =>
    obtain ⟨_, read, here⟩ := selected.read
    have front := udpFront_length (stands.reached.udp.rooms.words _ slot entry read here)
    rw [udpFront_now stands.reached stands.program minted selected] at front
    unfold UdpOptionsGo at stay
    push Not at stay
    obtain ⟨_, six, some_⟩ := stay
    refine .options (by rw [six]; rfl) fun none_ => some_ (UScalar.eq_of_val_eq ?_)
    rw [← front, none_]; rfl

#print axioms datagramRefused_of_ends_now
#print axioms datagramRefused_of_refused
#print axioms ends_now_room

end StackAccept
