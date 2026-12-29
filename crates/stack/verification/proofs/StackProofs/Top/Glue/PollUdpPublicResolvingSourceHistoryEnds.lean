import AddressOctets
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.UdpSourced

/-! # The source native code gives a public send

With a row whose own checks are true of the host, an accepted send has the source
check `.Unchecked`, or `.Held` and the host held the source, or it is the send
from 0.0.0.0 under the bootstrap permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private theorem from_be_zero4' : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide

private theorem from_be_zero6' : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide

private theorem v4_is_zero {a : Std.Array U8 4#usize} (h : core.num.U32.from_be_bytes a = 0#u32) :
    a = Array.repeat 4#usize 0#u8 := by
  rw [← AddressOctets.u32_to_from a, h, ← from_be_zero4', AddressOctets.u32_to_from]

private theorem v6_is_zero {a : Std.Array U8 16#usize} (h : core.num.U128.from_be_bytes a = 0#u128) :
    a = Array.repeat 16#usize 0#u8 := by
  rw [← AddressOctets.u128_to_from a, h, ← from_be_zero6', AddressOctets.u128_to_from]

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

/-- A check true of the unspecified address, for which the interface's own source stands, is true of that source. -/
private theorem own_check_true4 {c : Cfg} {a : Std.Array U8 4#usize} {sc : SourceCheck}
    (own : core.num.U32.from_be_bytes a = c.s4) (true_ : UdpRowCheckTrue c (coldWildcardZeroAddr .v4) sc) :
    UdpRowCheckTrue c (.V4 a) sc := by
  refine true_.imp_right (And.imp_right fun held => ?_)
  simp only [UdpEffect.checkOf, UdpEffect.checkHeld, coldWildcardZeroAddr, from_be_zero4', ↓reduceIte] at held
  simp_all [UdpEffect.checkOf, UdpEffect.checkHeld, UdpEffect.holdsOf]

private theorem own_check_true6 {c : Cfg} {a : Std.Array U8 16#usize} {sc : SourceCheck}
    (own : core.num.U128.from_be_bytes a = c.s6) (true_ : UdpRowCheckTrue c (coldWildcardZeroAddr .v6) sc) :
    UdpRowCheckTrue c (.V6 a) sc := by
  refine true_.imp_right (And.imp_right fun held => ?_)
  simp only [UdpEffect.checkOf, UdpEffect.checkHeld, coldWildcardZeroAddr, from_be_zero6', ↓reduceIte] at held
  simp_all [UdpEffect.checkOf, UdpEffect.checkHeld, UdpEffect.holdsOf]

/-- The checked half of `source_of`, shared by both bootstrap modes. -/
private theorem checked_half {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row) {l : addresses.Address}
    {sc : SourceCheck} : (do
      let checked ← (match row.address with
        | none => interface_source l c.s4 c.s6
        | some _ => bound_to row.address l)
      if checked then (match l with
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
    have wild := checks.2
    rw [address] at rest wild
    cases l <;> simp only [interface_source, lift, Std.bind_ok, decide_eq_true_eq] at rest <;> split at rest <;>
      obtain rfl := Library.ok_inj rest
    · exact own_check_true4 ‹_› wild.1
    · exact .inl rfl
    · exact own_check_true6 ‹_› wild.2
    · exact .inl rfl

private theorem source_of_true
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row) {l : addresses.Address} {sc : SourceCheck}
    (run : Socket.source_of refM mutM refP mutP row l c.s4 c.s6 = ok sc) :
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
structure UdpSendEnds (c : Cfg) (row : Socket U P) (to_ : sockets.udp.UdpTo) (loc : addresses.Address)
    (sc : SourceCheck) : Prop where
  srcPort : row.port ≠ 0#u16
  dstPort : to_.remote.port ≠ 0#u16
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
    {limits : Usize × Usize} {loc : addresses.Address} {sc : SourceCheck}
    (ends : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits (c.s4, c.s6) = ok (.Ok (loc, sc))) :
    UdpSendEnds c row to_ loc sc := by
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
    have nonzero : core.num.U32.from_be_bytes r ≠ 0#u32 := fun zero => nonzero (by simp [zero])
    change (if size > limit4 then _ else _) = _ at ends
    split at ends
    · cases Library.ok_inj ends
    have done : ∀ {o : Std.Array U8 4#usize}, UdpSendCheckTrue c row to_ (.V4 o) sc → loc = .V4 o →
        UdpSendEnds c row to_ loc sc := by
      rintro o check rfl
      exact ⟨srcPort, dstPort, by rw [remote]; rfl, .inl ⟨o, rfl, r, remote, nonzero⟩, check⟩
    cases named : to_.local with
    | none =>
      cases address : row.address with
      | none =>
        simp only [named, address] at ends
        obtain ⟨hl, hs⟩ := by simpa using Library.ok_inj ends
        have true_ := row_check_true checks (l := coldWildcardZeroAddr .v4) (.inr ⟨address, rfl⟩)
        exact done (.inr (hs ▸ true_)) hl.symm
      | some a =>
        cases a with
        | V6 _ => simp only [named, address] at ends; cases Library.ok_inj ends
        | V4 b =>
          simp only [named, address] at ends
          obtain ⟨hl, hs⟩ := by simpa using Library.ok_inj ends
          exact done (.inr (hs ▸ row_check_true checks (.inl address))) hl.symm
    | some l =>
      cases l with
      | V6 _ => simp only [named] at ends; cases Library.ok_inj ends
      | V4 b =>
        simp only [named] at ends
        obtain ⟨found, source, ends⟩ := Library.bind_ok_inv ends
        obtain ⟨hl, hs⟩ := by simpa using Library.ok_inj ends
        subst hs
        refine done ?_ hl.symm
        rcases source_of_true checks source with ⟨boot, acquiring, zero⟩ | true_
        · exact .inl ⟨boot, acquiring, named, zero⟩
        · exact .inr true_
  | V6 r =>
    simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at ends
    split at ends
    · cases Library.ok_inj ends
    rename_i nonzero
    have nonzero : core.num.U128.from_be_bytes r ≠ 0#u128 := fun zero => nonzero (by simp [zero])
    change (if size > limit6 then _ else _) = _ at ends
    split at ends
    · cases Library.ok_inj ends
    have done : ∀ {o : Std.Array U8 16#usize}, UdpSendCheckTrue c row to_ (.V6 o) sc → loc = .V6 o →
        UdpSendEnds c row to_ loc sc := by
      rintro o check rfl
      exact ⟨srcPort, dstPort, by rw [remote]; rfl, .inr ⟨o, rfl, r, remote, nonzero⟩, check⟩
    cases named : to_.local with
    | none =>
      cases address : row.address with
      | none =>
        simp only [named, address] at ends
        obtain ⟨hl, hs⟩ := by simpa using Library.ok_inj ends
        have true_ := row_check_true checks (l := coldWildcardZeroAddr .v6) (.inr ⟨address, rfl⟩)
        exact done (.inr (hs ▸ true_)) hl.symm
      | some a =>
        cases a with
        | V4 _ => simp only [named, address] at ends; cases Library.ok_inj ends
        | V6 b =>
          simp only [named, address] at ends
          obtain ⟨hl, hs⟩ := by simpa using Library.ok_inj ends
          exact done (.inr (hs ▸ row_check_true checks (.inl address))) hl.symm
    | some l =>
      cases l with
      | V4 _ => simp only [named] at ends; cases Library.ok_inj ends
      | V6 b =>
        simp only [named] at ends
        obtain ⟨found, source, ends⟩ := Library.bind_ok_inv ends
        obtain ⟨hl, hs⟩ := by simpa using Library.ok_inj ends
        subst hs
        refine done ?_ hl.symm
        rcases source_of_true checks source with ⟨boot, acquiring, zero⟩ | true_
        · exact .inl ⟨boot, acquiring, named, zero⟩
        · exact .inr true_

/-- The sources UDP has read are those of the host the state names. -/
theorem PublicSourceState.sources {UM Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (state : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) :
    (u.source4, u.source6) = ((cfgWithLive c₀ q.live).s4, (cfgWithLive c₀ q.live).s6) :=
  Prod.ext state.body.config.source4 state.body.config.source6

/-- For a public send: its source is the one it names, the one it is bound to, or the one the
host chose for it at the call. `sources` are those of the host at `c`. -/
theorem udpSendEnds_of_run
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {im : _root_.Ip.Calls.IpMemory} {st : stackOn! lm im}
    {c : Cfg} {row : Socket U P} (checks : UdpRowChecksTrue c row) {to_ : sockets.udp.UdpTo} {size : Usize}
    {limits : Usize × Usize} {sources : U32 × U128} (own : sources = (c.s4, c.s6)) {loc : addresses.Address} {sc : SourceCheck}
    (ends : udpEndsFrom refM mutM refP mutP st row to_ size limits sources = ok (.Ok (loc, sc))) :
    UdpSendEnds c row to_ loc sc := by
  subst own
  obtain ⟨given, sourced, ends⟩ := udpEndsFrom_inv ends
  obtain ⟨srcPort, dstPort, family, nonzero, check⟩ := ends_of_true checks ends
  rw [sourced.remote] at dstPort family nonzero
  refine ⟨srcPort, dstPort, family, nonzero, check.imp_left ?_⟩
  rintro ⟨boot, acquiring, named, rfl⟩
  exact ⟨boot, acquiring, sourced.zero_asked named rfl, rfl⟩

end Ends

#print axioms udpSendEnds_of_run

end StackGlue.Poll
