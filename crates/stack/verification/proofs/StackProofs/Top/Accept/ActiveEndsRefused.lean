import StackProofs.Acceptance.Refused
import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Accept.UdpSourceChosen
import FictionetStack.Groups.sockets_tcp_calls_active_ends

/-! # Why `connect` finds no ends to open

`active_ends` refuses with `Unaddressable` alone, and each time for a reason `ConnectRefused` names: a remote
no connection goes to, a source of the wrong kind, no address to send from, or IPv6 on a link too narrow for it
(RFC 9293 3.9.2.3, RFC 8200 5). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {R MB : Usize} {stack : Stack R MB}

open StackGlue.Poll

/-- An address `bad_remote` refuses is one no connection goes to. -/
theorem noRemote_of_bad_remote {a : addresses.Address} (run : sockets.tcp_calls.bad_remote a = ok true) :
    NoRemote a := by
  unfold sockets.tcp_calls.bad_remote at run
  cases a with
  | V4 octets =>
    simp only [lift, Std.bind_ok] at run
    have bad := Library.ok_inj run
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at bad
    unfold NoRemote
    dsimp only
    generalize core.num.U32.from_be_bytes octets = d at bad ⊢
    have bad : ((d.val < 16777216 ∨ 2130706432 ≤ d.val ∧ d.val < 2147483648) ∨
        3758096384 ≤ d.val ∧ d.val < 4026531840) ∨ d.val = 4294967295 := by scalar_tac
    omega
  | V6 octets =>
    simp only [lift, Std.bind_ok] at run
    have bad := Library.ok_inj run
    simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
    unfold NoRemote
    dsimp only
    generalize core.num.U128.from_be_bytes octets = d at bad ⊢
    have bad : d.val ≤ 1 ∨ 338953138925153547590470800371487866880 ≤ d.val := by scalar_tac
    have high : d.val < 2 ^ 128 := d.hBounds
    omega

theorem unspecified_of_run {a : addresses.Address} (run : sockets.udp_calls.unspecified a = ok true) :
    Unspecified a := by
  unfold sockets.udp_calls.unspecified at run
  cases a <;>
  · simp only [lift, Std.bind_ok] at run
    have zero := of_decide_eq_true (Library.ok_inj run)
    unfold Unspecified valueOf
    dsimp only
    rw [zero]; rfl

/-- The broadcast address of a network, by the network's number and by the address's own. -/
private theorem broadcast_shares {size network a : Nat} (some_ : 0 < size) :
    a = network / size * size + (size - 1) ↔ a / size = network / size ∧ a % size = size - 1 := by
  refine ⟨fun is => ?_, fun ⟨shares, last⟩ => by rw [← shares, ← last]; exact (Nat.div_add_mod' a size).symm⟩
  have last : size - 1 < size := by omega
  rw [Nat.mul_comm] at is
  subst is
  exact ⟨by rw [Nat.mul_add_div some_, Nat.div_eq_of_lt last, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt last]⟩

/-- `directed_broadcast` answers yes exactly for the broadcast address of a network the interface is on. -/
theorem directed_broadcast_iff {cx : iface.context.Context} {octets : Std.Array U8 4#usize} :
    iface.context.Context.directed_broadcast cx (core.num.U32.from_be_bytes octets) = ok true ↔
      DirectedBroadcast cx.addressing (.V4 octets) := by
  rw [directed_broadcast_eq, ok.injEq, List.any_eq_true]
  constructor
  · rintro ⟨c, mem, reads⟩
    obtain ⟨short, value⟩ := (broadcastOf4_reads _ c).mp reads
    exact ⟨rfl, _, List.mem_map.mpr ⟨c, mem, rfl⟩, short, (broadcast_shares (Nat.two_pow_pos _)).mp value⟩
  · rintro ⟨-, _, listed, short, value⟩
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp listed
    exact ⟨c, mem, (broadcastOf4_reads _ c).mpr ⟨short, (broadcast_shares (Nat.two_pow_pos _)).mpr value⟩⟩

/-- A connect the ends of which `active_ends` chose goes to no broadcast address of the interface's networks. -/
theorem notBroadcast_of_active_ends {cx : iface.context.Context} {remote : sockets.Endpoint}
    {from_ : sockets.ListenEndpoint} {chosen : addresses.Address × Bool}
    (run : sockets.tcp_calls.active_ends cx stack remote from_ = ok (.Ok chosen)) :
    ¬ DirectedBroadcast cx.addressing remote.address := by
  intro broadcast
  unfold sockets.tcp_calls.active_ends at run
  cases there : remote.address with
  | V4 octets =>
    rw [there] at run broadcast
    simp only [lift, Std.bind_ok, directed_broadcast_iff.mpr broadcast, ↓reduceIte] at run
    cases Library.ok_inj run
  | V6 octets => rw [there] at broadcast; cases broadcast.1

section

variable {o : Offsets} {s : Settings} {r : Records} {g : Program} {cx : iface.context.Context}
  {handle : sockets.TcpHandle} {remote : sockets.Endpoint} {from_ : sockets.ListenEndpoint}

/-- The last test of `active_ends`, for the source it chose. -/
private theorem refused_of_test {source : addresses.Address} {same bad : Bool}
    (named : from_.address = some source ∨ same = true) (family : same = false → isV6 source ≠ isV6 remote.address)
    (badRun : sockets.tcp_calls.bad_remote remote.address = ok bad)
    (why : (decide ¬same = true || decide (remote.port = 0#u16) || bad) = true) :
    ConnectRefused o s r g cx.addressing handle remote from_ .Unaddressable := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true] at why
  rcases why with (other | zero) | rfl
  · rcases named with named | same_
    · exact .source ⟨source, named, .inr (family other)⟩
    · exact nomatch other.symm.trans same_
  · exact .remote (.inr (.inr zero))
  · exact .remote (.inl (noRemote_of_bad_remote badRun))

/-- **Every refusal of `active_ends` has a reason of `ConnectRefused`.** `mtu`: the settings have the MTU the
interface shows. `unsourced`: the stack chooses no source only where the host has none. -/
theorem connectRefused_of_active_ends (mtu : s.mtu = cx.device_ip_mtu)
    (unsourced : Stack.source_for stack remote.address = ok none → SourceFor s r cx.addressing remote.address none)
    {e : sockets.tcp.ConnectError} (run : sockets.tcp_calls.active_ends cx stack remote from_ = ok (.Err e)) :
    ConnectRefused o s r g cx.addressing handle remote from_ e := by
  unfold sockets.tcp_calls.active_ends at run
  cases there : remote.address with
  | V4 octets =>
    rw [there] at run
    simp only [lift, Std.bind_ok] at run
    obtain ⟨broad, broadRun, run⟩ := Library.bind_ok_inv run
    split at run
    next yes =>
      cases Library.ok_inj run
      subst yes
      exact .remote (.inr (.inl (there ▸ directed_broadcast_iff.mp broadRun)))
    next =>
    cases asked : from_.address with
    | none =>
      rw [asked] at run
      obtain ⟨found, source, run⟩ := Library.bind_ok_inv run
      cases found with
      | none =>
        cases Library.ok_inj run
        exact .noSource asked (unsourced (there ▸ source))
      | some a =>
        obtain ⟨same, sameRun, run⟩ := Library.bind_ok_inv run
        obtain ⟨bad, badRun, run⟩ := Library.bind_ok_inv run
        have family := family_of_picked (source_for_iff.mp source)
        have same_ : same = true := by
          cases a with
          | V4 _ => exact (Library.ok_inj sameRun).symm
          | V6 _ => cases family
        split at run
        next why =>
          cases Library.ok_inj run
          exact refused_of_test (source := a) (.inr same_) (fun no => nomatch no.symm.trans same_) (there ▸ badRun) why
        next => cases Library.ok_inj run
    | some a =>
      rw [asked] at run
      obtain ⟨zero, zeroRun, run⟩ := Library.bind_ok_inv run
      split at run
      next yes =>
        cases Library.ok_inj run
        subst yes
        exact .source ⟨a, asked, .inl (unspecified_of_run zeroRun)⟩
      next =>
      obtain ⟨same, sameRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨bad, badRun, run⟩ := Library.bind_ok_inv run
      split at run
      next why =>
        cases Library.ok_inj run
        refine refused_of_test (.inl asked) (fun no => ?_) (there ▸ badRun) why
        rw [there]
        cases a with
        | V4 _ => exact nomatch no.symm.trans (Library.ok_inj sameRun).symm
        | V6 _ => exact Bool.noConfusion
      next => cases Library.ok_inj run
  | V6 octets =>
    rw [there] at run
    obtain ⟨width, widthRun, run⟩ := Library.bind_ok_inv run
    unfold iface.context.Context.impl.device_ip_mtu at widthRun
    obtain rfl := Library.ok_inj widthRun
    split at run
    next small =>
      cases Library.ok_inj run
      have least : fictionet_layer_link.nd.MIN_LINK_MTU.val = 1280 := by
        unfold fictionet_layer_link.nd.MIN_LINK_MTU; rfl
      have small : cx.device_ip_mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val := small
      exact .narrow (by rw [there]; rfl) (by rw [mtu]; omega)
    next =>
    cases asked : from_.address with
    | none =>
      rw [asked] at run
      obtain ⟨found, source, run⟩ := Library.bind_ok_inv run
      cases found with
      | none =>
        cases Library.ok_inj run
        exact .noSource asked (unsourced (there ▸ source))
      | some a =>
        obtain ⟨same, sameRun, run⟩ := Library.bind_ok_inv run
        obtain ⟨bad, badRun, run⟩ := Library.bind_ok_inv run
        have family := family_of_picked (source_for_iff.mp source)
        have same_ : same = true := by
          cases a with
          | V4 _ => cases family
          | V6 _ => exact (Library.ok_inj sameRun).symm
        split at run
        next why =>
          cases Library.ok_inj run
          exact refused_of_test (source := a) (.inr same_) (fun no => nomatch no.symm.trans same_) (there ▸ badRun) why
        next => cases Library.ok_inj run
    | some a =>
      rw [asked] at run
      obtain ⟨zero, zeroRun, run⟩ := Library.bind_ok_inv run
      split at run
      next yes =>
        cases Library.ok_inj run
        subst yes
        exact .source ⟨a, asked, .inl (unspecified_of_run zeroRun)⟩
      next =>
      obtain ⟨same, sameRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨bad, badRun, run⟩ := Library.bind_ok_inv run
      split at run
      next why =>
        cases Library.ok_inj run
        refine refused_of_test (.inl asked) (fun no => ?_) (there ▸ badRun) why
        rw [there]
        cases a with
        | V4 _ => exact Bool.noConfusion
        | V6 _ => exact nomatch no.symm.trans (Library.ok_inj sameRun).symm
      next => cases Library.ok_inj run

end

#print axioms connectRefused_of_active_ends

end StackAccept
