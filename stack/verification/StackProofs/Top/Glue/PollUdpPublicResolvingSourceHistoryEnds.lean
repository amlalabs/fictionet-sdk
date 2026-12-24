import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.UdpSourced

/-! # The source native code gives a public send

With a row whose own checks are true of the host, an accepted send has the source
check `.Unchecked`, or `.Held` and the host held the source, or it is the send
from 0.0.0.0 under the bootstrap permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem from_be_zero4' : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide

private theorem from_be_zero6' : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide

private theorem v4_is_zero {a : Std.Array U8 4#usize} (h : core.num.U32.from_be_bytes a = 0#u32) :
    a = Array.repeat 4#usize 0#u8 := by
  rw [← to_from_u32 a, h, ← from_be_zero4', to_from_u32]

private theorem v6_is_zero {a : Std.Array U8 16#usize} (h : core.num.U128.from_be_bytes a = 0#u128) :
    a = Array.repeat 16#usize 0#u8 := by
  rw [← to_from_u128 a, h, ← from_be_zero6', to_from_u128]

/-- An address whose octets are all zero is the wildcard of its family. -/
theorem zero_address_wildcard {l : addresses.Address} (zero : (toAddress l).zero = true) :
    (∃ o, l = .V4 o ∧ l = coldWildcardZeroAddr .v4) ∨ (∃ o, l = .V6 o ∧ l = coldWildcardZeroAddr .v6) := by
  cases l with
  | V4 a =>
    refine .inl ⟨a, rfl, congrArg _ (v4_is_zero ?_)⟩
    by_contra nonzero
    rw [toAddress_v4_not_zero a nonzero] at zero
    cases zero
  | V6 a =>
    refine .inr ⟨a, rfl, congrArg _ (v6_is_zero ?_)⟩
    by_contra nonzero
    rw [toAddress_v6_not_zero a nonzero] at zero
    cases zero

/-- What an accepted send's source check says of the host at `c`. -/
def UdpSendCheckTrue {U P : Type} (c : Cfg) (row : Socket U P) (to_ : sockets.udp.UdpTo)
    (loc : addresses.Address) (sc : SourceCheck) : Prop :=
  (sc = .Unspecified ∧ row.bootstrap = .Acquiring ∧ to_.local = some loc ∧ loc = coldWildcardZeroAddr .v4) ∨
    UdpRowCheckTrue c loc sc

section Ends

variable {U P : Type}

private def familyCheck (row : Socket U P) : addresses.Address → SourceCheck
  | .V4 _ => row.checked4
  | .V6 _ => row.checked6

/-- The row's check for the family of `l`, when `l` is the address it was made for. -/
private theorem row_check_true {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row)
    {l : addresses.Address} (for_ : row.address = some l ∨ row.address = none ∧ (toAddress l).zero = true) :
    UdpRowCheckTrue c l (familyCheck row l) := by
  replace checks := checks.2
  rcases for_ with bound | ⟨every, zero⟩
  · rw [bound] at checks
    cases l with
    | V4 a => exact checks.1
    | V6 a => exact checks.2
  · rw [every] at checks
    rcases zero_address_wildcard zero with ⟨o, rfl, eq⟩ | ⟨o, rfl, eq⟩
    · rw [eq]; exact checks.1
    · rw [eq]; exact checks.2

/-- The checked half of `source_of`, shared by both bootstrap modes. -/
private theorem checked_half {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row) {l : addresses.Address}
    {sc : SourceCheck} : (do
      let bound ← (match row.address with
        | none => unspecified l
        | some _ => bound_to row.address l)
      if bound then (match l with
        | .V4 _ => ok row.checked4
        | .V6 _ => ok row.checked6) else ok SourceCheck.Unchecked) = ok sc → UdpRowCheckTrue c l sc := by
  intro rest
  cases address : row.address with
  | some a =>
    rw [address] at rest
    simp only [bound_to_some_eq, Std.bind_ok, decide_eq_true_eq] at rest
    split at rest
    · rename_i same_
      subst same_
      have true_ := row_check_true checks (.inl address)
      cases a <;> (obtain rfl := Library.ok_inj rest; exact true_)
    · obtain rfl := Library.ok_inj rest; exact .inl rfl
  | none =>
    rw [address] at rest
    cases l with
    | V4 a =>
      by_cases zero : core.num.U32.from_be_bytes a = 0#u32
      · have true_ := row_check_true checks (l := .V4 a) (.inr ⟨address, by rw [v4_is_zero zero]; rfl⟩)
        simp only [unspecified, lift, Std.bind_ok, zero, decide_true, ↓reduceIte] at rest
        obtain rfl := Library.ok_inj rest; exact true_
      · simp [unspecified, lift, Std.bind_ok, zero] at rest
        exact .inl rest.symm
    | V6 a =>
      by_cases zero : core.num.U128.from_be_bytes a = 0#u128
      · have true_ := row_check_true checks (l := .V6 a) (.inr ⟨address, by rw [v6_is_zero zero]; rfl⟩)
        simp only [unspecified, lift, Std.bind_ok, zero, decide_true, ↓reduceIte] at rest
        obtain rfl := Library.ok_inj rest; exact true_
      · simp [unspecified, lift, Std.bind_ok, zero] at rest
        exact .inl rest.symm

private theorem source_of_true
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row) {l : addresses.Address} {sc : SourceCheck}
    (run : Socket.source_of refM mutM refP mutP row l = ok sc) :
    (sc = .Unspecified ∧ row.bootstrap = .Acquiring ∧ l = coldWildcardZeroAddr .v4) ∨ UdpRowCheckTrue c l sc := by
  have checked := checked_half checks (l := l) (sc := sc)
  unfold Socket.source_of at run
  cases boot : row.bootstrap with
  | Off =>
    rw [boot] at run
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    exact .inr (checked run)
  | Acquiring =>
    rw [boot] at run
    simp only [Std.bind_ok, ↓reduceIte] at run
    cases l with
    | V6 a =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      exact .inr (checked run)
    | V4 a =>
      by_cases zero : core.num.U32.from_be_bytes a = 0#u32
      · simp only [lift, Std.bind_ok, zero, ↓reduceIte] at run
        exact .inl ⟨(Library.ok_inj run).symm, rfl, congrArg _ (v4_is_zero zero)⟩
      · simp only [lift, Std.bind_ok, zero, Bool.false_eq_true, ↓reduceIte] at run
        exact .inr (checked run)

/-- What an accepted `ends_of` read, with the row's checks true at `c`. -/
structure UdpSendEnds (c : Cfg) (row : Socket U P) (to_ : sockets.udp.UdpTo) (loc rem : addresses.Address)
    (sc : SourceCheck) : Prop where
  srcPort : row.port ≠ 0#u16
  dstPort : to_.remote.port ≠ 0#u16
  remote : rem = to_.remote.address
  family : same_family loc to_.remote.address = ok true
  /-- The remote is a nonzero address. -/
  nonzero : (∃ o, loc = .V4 o ∧ coldWildcardFamilyMatches .v4 to_.remote.address) ∨
    (∃ o, loc = .V6 o ∧ coldWildcardFamilyMatches .v6 to_.remote.address)
  check : UdpSendCheckTrue c row to_ loc sc

/-- `udpSendEnds_of_run`, once the source is known. -/
private theorem ends_of_true
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row) {to_ : sockets.udp.UdpTo} {size : Usize}
    {limits : Usize × Usize} {loc rem : addresses.Address} {sc : SourceCheck}
    (ends : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits = ok (.Ok (loc, rem, sc))) :
    UdpSendEnds c row to_ loc rem sc := by
  obtain ⟨limit4, limit6⟩ := limits
  unfold sockets.udp_calls.ends_of at ends
  by_cases ports : (row.port = 0#u16) || (to_.remote.port = 0#u16)
  · simp only [ports, ↓reduceIte] at ends; cases Library.ok_inj ends
  simp only [ports, Bool.false_eq_true, ↓reduceIte] at ends
  obtain ⟨srcPort, dstPort⟩ : row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 := by simpa using ports
  cases remote : to_.remote.address with
  | V4 r =>
    simp only [remote, lift, Std.bind_ok] at ends
    split at ends
    · cases Library.ok_inj ends
    rename_i nonzero
    change (if size > limit4 then _ else _) = _ at ends
    split at ends
    · cases Library.ok_inj ends
    have done : ∀ {o : Std.Array U8 4#usize}, UdpSendCheckTrue c row to_ (.V4 o) sc → loc = .V4 o → rem = .V4 r →
        UdpSendEnds c row to_ loc rem sc := by
      rintro o check rfl rfl
      exact ⟨srcPort, dstPort, remote.symm, by rw [remote]; rfl, .inl ⟨o, rfl, r, remote, nonzero⟩, check⟩
    cases named : to_.local with
    | none =>
      cases address : row.address with
      | none =>
        simp only [named, address] at ends
        obtain ⟨hl, hr, hs⟩ := by simpa using Library.ok_inj ends
        have true_ := row_check_true checks (l := coldWildcardZeroAddr .v4) (.inr ⟨address, rfl⟩)
        exact done (.inr (hs ▸ true_)) hl.symm hr.symm
      | some a =>
        cases a with
        | V6 _ => simp only [named, address] at ends; cases Library.ok_inj ends
        | V4 b =>
          simp only [named, address] at ends
          obtain ⟨hl, hr, hs⟩ := by simpa using Library.ok_inj ends
          exact done (.inr (hs ▸ row_check_true checks (.inl address))) hl.symm hr.symm
    | some l =>
      cases l with
      | V6 _ => simp only [named] at ends; cases Library.ok_inj ends
      | V4 b =>
        simp only [named] at ends
        obtain ⟨found, source, ends⟩ := Library.bind_ok_inv ends
        obtain ⟨hl, hr, hs⟩ := by simpa using Library.ok_inj ends
        subst hs
        refine done ?_ hl.symm hr.symm
        rcases source_of_true checks source with ⟨boot, acquiring, zero⟩ | true_
        · exact .inl ⟨boot, acquiring, named, zero⟩
        · exact .inr true_
  | V6 r =>
    simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at ends
    split at ends
    · cases Library.ok_inj ends
    rename_i nonzero
    have nonzero : core.num.U128.from_be_bytes r ≠ 0#u128 := (by simpa using nonzero : _ ∧ _).1
    change (if size > limit6 then _ else _) = _ at ends
    split at ends
    · cases Library.ok_inj ends
    have done : ∀ {o : Std.Array U8 16#usize}, UdpSendCheckTrue c row to_ (.V6 o) sc → loc = .V6 o → rem = .V6 r →
        UdpSendEnds c row to_ loc rem sc := by
      rintro o check rfl rfl
      exact ⟨srcPort, dstPort, remote.symm, by rw [remote]; rfl, .inr ⟨o, rfl, r, remote, nonzero⟩, check⟩
    cases named : to_.local with
    | none =>
      cases address : row.address with
      | none =>
        simp only [named, address] at ends
        obtain ⟨hl, hr, hs⟩ := by simpa using Library.ok_inj ends
        have true_ := row_check_true checks (l := coldWildcardZeroAddr .v6) (.inr ⟨address, rfl⟩)
        exact done (.inr (hs ▸ true_)) hl.symm hr.symm
      | some a =>
        cases a with
        | V4 _ => simp only [named, address] at ends; cases Library.ok_inj ends
        | V6 b =>
          simp only [named, address] at ends
          obtain ⟨hl, hr, hs⟩ := by simpa using Library.ok_inj ends
          exact done (.inr (hs ▸ row_check_true checks (.inl address))) hl.symm hr.symm
    | some l =>
      cases l with
      | V4 _ => simp only [named] at ends; cases Library.ok_inj ends
      | V6 b =>
        simp only [named] at ends
        obtain ⟨found, source, ends⟩ := Library.bind_ok_inv ends
        obtain ⟨hl, hr, hs⟩ := by simpa using Library.ok_inj ends
        subst hs
        refine done ?_ hl.symm hr.symm
        rcases source_of_true checks source with ⟨boot, acquiring, zero⟩ | true_
        · exact .inl ⟨boot, acquiring, named, zero⟩
        · exact .inr true_

/-- For a public send: its source is the one it names, the one it is bound to, or the one the
host chose for it at the call. -/
theorem udpSendEnds_of_run
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {R MB : Std.Usize} {st : Stack R MB}
    {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row) {to_ : sockets.udp.UdpTo} {size : Usize}
    {limits : Usize × Usize} {loc rem : addresses.Address} {sc : SourceCheck}
    (ends : udpEndsFrom refM mutM refP mutP st row to_ size limits = ok (.Ok (loc, rem, sc))) :
    UdpSendEnds c row to_ loc rem sc := by
  obtain ⟨given, sourced, ends⟩ := udpEndsFrom_inv ends
  obtain ⟨srcPort, dstPort, remote, family, nonzero, check⟩ := ends_of_true checks ends
  rw [sourced.remote] at dstPort remote family nonzero
  refine ⟨srcPort, dstPort, remote, family, nonzero, check.imp_left ?_⟩
  rintro ⟨boot, acquiring, named, rfl⟩
  exact ⟨boot, acquiring, sourced.zero_asked named rfl, rfl⟩

end Ends

#print axioms udpSendEnds_of_run

end StackGlue.Poll
