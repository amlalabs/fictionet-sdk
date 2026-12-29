import StackProofs.Top.Glue.PollUdpSendLimits

/-! # Why the ends of a datagram are refused

`ends_of` judges the ports, the remote, the size and the family of the source, in that order. `UdpEndsRefused` has one arm
for each. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The part of `limits` a send to `remote` is held to: the first for IPv4, the second for IPv6. -/
def familyPart (remote : addresses.Address) (limits : Usize × Usize) : Usize :=
  match remote with
  | .V4 _ => limits.1
  | .V6 _ => limits.2

/-- Whether `remote`'s family is enabled under `limits`: IPv4 always is; IPv6 is while its limit is
not zero (a link MTU under 1280 sets it to zero, RFC 8200 section 5). -/
def familyEnabled (remote : addresses.Address) (limits : Usize × Usize) : Prop :=
  match remote with
  | .V4 _ => True
  | .V6 _ => limits.2 ≠ 0#usize

/-- A datagram may go to `remote`, which is neither the unspecified address of its family nor one that is only for the host itself:
the check `ends_of` makes before the size. -/
def remoteGiven (remote : addresses.Address) : Prop :=
  match remote with
  | .V4 r => ¬ (core.num.U32.from_be_bytes r < 0x01000000#u32 ∨
      0x7F000000#u32 ≤ core.num.U32.from_be_bytes r ∧ core.num.U32.from_be_bytes r < 0x80000000#u32)
  | .V6 r => ¬ core.num.U128.from_be_bytes r ≤ 1#u128

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- Why a datagram of `size` octets to `to_` from `row` is refused under `limits`. -/
inductive UdpEndsRefused (row : Socket M P) (to_ : sockets.udp.UdpTo) (size : Usize) (limits : Usize × Usize) :
    sockets.udp.UdpSendError → Prop
  | unbound (none_ : row.port = 0#u16) : UdpEndsRefused row to_ size limits .Unaddressable
  | remote (none_ : ¬ remoteGiven to_.remote.address ∨ to_.remote.port = 0#u16) :
      UdpEndsRefused row to_ size limits .Unaddressable
  | disabled (off : ¬ familyEnabled to_.remote.address limits) : UdpEndsRefused row to_ size limits .Unaddressable
  | large (enabled : familyEnabled to_.remote.address limits) (over : size > familyPart to_.remote.address limits) :
      UdpEndsRefused row to_ size limits .TooLarge
  /-- The source named, or the one the socket is bound to, is of the other family. -/
  | source {a : addresses.Address} (named : to_.local = some a ∨ to_.local = none ∧ row.address = some a)
      (other : ¬ udpSameFamily a to_.remote.address) : UdpEndsRefused row to_ size limits .Unaddressable

theorem ends_of_refused {row : Socket M P} {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize}
    {sources : U32 × U128} {why : sockets.udp.UdpSendError}
    (run : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits sources = ok (.Err why)) :
    UdpEndsRefused row to_ size limits why := by
  obtain ⟨limit4, limit6⟩ := limits
  obtain ⟨_, _⟩ := sources
  unfold sockets.udp_calls.ends_of at run
  split at run
  · rename_i ports
    cases Library.ok_inj run
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ports
    exact ports.elim .unbound fun none_ => .remote (.inr none_)
  cases remote : to_.remote.address with
  | V4 r | V6 r =>
    simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at run
    split at run
    · rename_i none_
      cases Library.ok_inj run
      first
      | exact .remote (.inl (by rw [remote]; exact fun given => given (by simpa using none_)))
      | (simp only [Bool.or_eq_true, decide_eq_true_eq] at none_
         exact none_.elim (fun zero => .remote (.inl (by rw [remote]; exact fun given => given zero)))
          fun off => .disabled (by rw [remote]; exact fun on => on off))
    rename_i given
    split at run
    · rename_i over
      cases Library.ok_inj run
      exact .large (by rw [remote]; first | trivial | (simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at given; exact given.2))
        (by rw [remote]; exact over)
    cases loc : to_.local with
    | some a =>
      rw [loc] at run
      cases a <;> dsimp only at run <;> first
        | (cases Library.ok_inj run; exact .source (.inl loc) (by rw [remote]; exact id))
        | (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run)
    | none =>
      rw [loc] at run
      cases bound : row.address with
      | none => rw [bound] at run; cases Library.ok_inj run
      | some a =>
        rw [bound] at run
        cases a <;> cases Library.ok_inj run
        exact .source (.inr ⟨loc, bound⟩) (by rw [remote]; exact id)

/-- What `ends_of` takes goes to a remote that a datagram may go to. -/
theorem ends_of_remote {row : Socket M P} {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize}
    {sources : U32 × U128} {ends : addresses.Address × SourceCheck}
    (run : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits sources = ok (.Ok ends)) :
    remoteGiven to_.remote.address := by
  obtain ⟨_, _⟩ := limits
  obtain ⟨_, _⟩ := sources
  unfold sockets.udp_calls.ends_of at run
  split at run
  · cases Library.ok_inj run
  cases remote : to_.remote.address <;> simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at run <;> split at run
  · cases Library.ok_inj run
  · rename_i given; simpa [remoteGiven] using given
  · cases Library.ok_inj run
  · rename_i given; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at given; exact given.1

#print axioms ends_of_refused
#print axioms ends_of_remote

end StackGlue.Poll
