import FictionetStack.Groups.sockets_udp_calls_sourced
import FictionetStack.Groups.sockets_udp_calls_ends_of
import IpLayer.Top.Routes.SelectSource4Loop
import IpLayer.Top.Routes.Source6
import StackProofs.Effect.Tx.Memory
import UdpLayer.Top.Address

/-! # The source of a send that names none

`sourced` fills in the source of a send when neither the call nor the socket names one: the
address IP answers for that destination, of those the host holds at the call. `UdpSourced` says
which send it gives back. A send that names the unspecified address keeps it (`UdpNamesEvery`).

Only this file unfolds `sockets.udp_calls.sourced`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc (toAddress)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The unspecified address of the family of an address. -/
def udpZeroLike : addresses.Address → addresses.Address
  | .V4 _ => .V4 (Array.repeat 4#usize 0#u8)
  | .V6 _ => .V6 (Array.repeat 16#usize 0#u8)

/-- The source IP answers for a datagram to `remote`, of the addresses the host holds now, or
none. What it answers is IP's `select_source4_rfc` (RFC 1122 3.3.4.3) and `source_for6_rfc`
(RFC 6724 5). -/
def UdpSourceFor (st : Stack R MB) (remote : addresses.Address) (source : Option addresses.Address) : Prop :=
  match remote with
  | .V4 r => ∃ answer, fictionet_layer_ip.routes.select_source4 (Array.to_slice st.ip.host.v4) st.ip.host.v4_len
      (core.num.U32.from_be_bytes r) = ok answer ∧
      source = answer.map fun a => .V4 (core.num.U32.to_be_bytes a)
  | .V6 r => ∃ answer, fictionet_layer_ip.Host.source_for6 (ipMem R MB) st.ip.host
      (core.num.U128.from_be_bytes r) = ok answer ∧
      source = answer.map fun a => .V6 (core.num.U128.to_be_bytes a)

/-- The send `sourced` gives back for the send `asked` of a socket bound to `bound`. -/
inductive UdpSourced (st : Stack R MB) (bound : Option addresses.Address) (asked : sockets.udp.UdpTo) :
    sockets.udp.UdpTo → Prop
  /-- The call or the socket names a source. -/
  | named (source : asked.local ≠ none ∨ bound ≠ none) : UdpSourced st bound asked asked
  /-- Neither does, and the host holds an address for the destination. -/
  | chosen {source : addresses.Address} (unnamed : asked.local = none) (free : bound = none)
      (picked : UdpSourceFor st asked.remote.address (some source)) :
      UdpSourced st bound asked { asked with «local» := some source }
  /-- Neither does, and the host holds none. -/
  | nothing (unnamed : asked.local = none) (free : bound = none)
      (picked : UdpSourceFor st asked.remote.address none) : UdpSourced st bound asked asked

variable {st : Stack R MB} {bound : Option addresses.Address} {asked to_ : sockets.udp.UdpTo}

/-- `sourced`, exactly. -/
theorem sourced_spec (run : sockets.udp_calls.sourced st bound asked = ok to_) : UdpSourced st bound asked to_ := by
  obtain ⟨⟨address, port⟩, loc⟩ := asked
  unfold sockets.udp_calls.sourced at run
  cases loc with
  | some => obtain rfl := Library.ok_inj run; exact .named (.inl (by simp))
  | none =>
  cases bound with
  | some => obtain rfl := Library.ok_inj run; exact .named (.inr (by simp))
  | none =>
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok] at run
  cases address <;> obtain ⟨answer, picked, run⟩ := Library.bind_ok_inv run <;> cases answer <;>
    obtain rfl := Library.ok_inj run
  · exact .nothing rfl rfl ⟨_, picked, rfl⟩
  · exact .chosen rfl rfl ⟨_, picked, rfl⟩
  · exact .nothing rfl rfl ⟨_, picked, rfl⟩
  · exact .chosen rfl rfl ⟨_, picked, rfl⟩

/-- A send whose source is named, in the call or at bind, stays as it is. -/
theorem sourced_named (source : asked.local ≠ none ∨ bound ≠ none) :
    sockets.udp_calls.sourced st bound asked = ok asked := by
  obtain ⟨remote, loc⟩ := asked
  unfold sockets.udp_calls.sourced
  cases loc with
  | some => rfl
  | none =>
  cases bound with
  | some => rfl
  | none => simp at source

/-- `sourced` returns while IP's configured addresses fit their places. -/
theorem sourced_returns (small : st.ip.host.six.len.val ≤ 8) (bound : Option addresses.Address)
    (asked : sockets.udp.UdpTo) : ∃ to_, sockets.udp_calls.sourced st bound asked = ok to_ := by
  obtain ⟨⟨address, port⟩, loc⟩ := asked
  unfold sockets.udp_calls.sourced
  cases loc with
  | some => exact ⟨_, rfl⟩
  | none =>
  cases bound with
  | some => exact ⟨_, rfl⟩
  | none =>
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok]
  cases address with
  | V4 r =>
    obtain ⟨answer, run, _⟩ := IpLayerRoutes.select_source4_rfc (Array.to_slice st.ip.host.v4)
      st.ip.host.v4_len (core.num.U32.from_be_bytes r)
    simp only [run, Std.bind_ok]
    cases answer <;> exact ⟨_, rfl⟩
  | V6 r =>
    obtain ⟨answer, run, _⟩ := IpLayerRoutes.source_for6_spec (mem := ipMem R MB) (h := st.ip.host) rfl small
      (core.num.U128.from_be_bytes r)
    simp only [run, Std.bind_ok]
    cases answer <;> exact ⟨_, rfl⟩

theorem UdpSourced.remote (sourced : UdpSourced st bound asked to_) : to_.remote = asked.remote := by
  cases sourced <;> rfl

/-- A source IP answers is a nonzero address of the destination's family. -/
theorem UdpSourceFor.nonzero {remote source : addresses.Address} (picked : UdpSourceFor st remote (some source)) :
    (toAddress source).zero = false := by
  cases remote with
  | V4 r =>
    obtain ⟨answer, run, is_⟩ := picked
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp is_.symm
    obtain ⟨answer', run', chosen⟩ := IpLayerRoutes.select_source4_rfc (Array.to_slice st.ip.host.v4)
      st.ip.host.v4_len (core.num.U32.from_be_bytes r)
    obtain rfl := Library.ok_inj (run.symm.trans run')
    obtain ⟨⟨_, _, valid, is_⟩, _⟩ := chosen
    rw [UdpLayerTop.toAddress_v4_zero, UdpLayerRfc.from_to_u32]
    refine decide_eq_false fun zero => ?_
    obtain rfl : a = 0#u32 := UScalar.eq_of_val_eq (congrArg BitVec.toNat zero)
    rw [is_] at valid
    exact valid.1 (by decide)
  | V6 r =>
    obtain ⟨answer, run, is_⟩ := picked
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp is_.symm
    rw [UdpLayerTop.toAddress_v6_zero, UdpLayerRfc.from_to_u128]
    exact decide_eq_false fun zero =>
      IpLayerRoutes.source_for6_nonzero run (UScalar.eq_of_val_eq (congrArg BitVec.toNat zero))

/-- The unspecified address is in a send only when the call named it. -/
theorem UdpSourced.zero_asked (sourced : UdpSourced st bound asked to_) {loc : addresses.Address}
    (is_ : to_.local = some loc) (zero : (toAddress loc).zero = true) : asked.local = some loc := by
  cases sourced with
  | named | nothing => exact is_
  | chosen _ _ picked =>
    obtain rfl := Option.some.inj is_
    rw [picked.nonzero] at zero
    cases zero

/-- A named source stays. -/
theorem UdpSourced.kept (sourced : UdpSourced st bound asked to_) (source : asked.local ≠ none ∨ bound ≠ none) :
    to_ = asked := by
  cases sourced with
  | named | nothing => rfl
  | chosen unnamed free => exact absurd source (by simp [unnamed, free])

section Named

variable {U P : Type}

/-- An address with a nonzero octet reads as a nonzero number. -/
theorem explicit_address_nonzero : ∀ {source : addresses.Address},
    (toAddress source).zero = false →
    match source with
    | .V4 a => core.num.U32.from_be_bytes a ≠ 0#u32
    | .V6 a => core.num.U128.from_be_bytes a ≠ 0#u128
  | .V4 a, h => fun h0 => by
      have hBytes : a = core.num.U32.to_be_bytes 0#u32 := by rw [← h0, UdpLayerSim.to_from_u32]
      have hZero : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
        rw [CodecMeaning.u32_to_be_bytes]; decide
      subst hBytes
      simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hZero] at h
  | .V6 a, h => fun h0 => by
      have hBytes : a = core.num.U128.to_be_bytes 0#u128 := by rw [← h0, UdpLayerSim.to_from_u128]
      have hZero : (core.num.U128.to_be_bytes 0#u128).val = List.replicate 16 0#u8 := by
        rw [CodecMeaning.u128_to_be_bytes]; decide
      subst hBytes
      simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hZero] at h

/-- `Socket::source_of` a nonzero address on a row bound to every address is
`SourceCheck::Unchecked`. -/
theorem source_of_explicit_unchecked
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {row : Socket U P} {source : addresses.Address}
    (anyAddress : row.address = none) (nonzero : (toAddress source).zero = false) :
    Socket.source_of refM mutM refP mutP row source = ok .Unchecked := by
  have hNum := explicit_address_nonzero nonzero
  unfold Socket.source_of
  cases hBoot : row.bootstrap <;> cases source <;>
    simp_all [unspecified, lift]

/-- `ends_of` a nonzero named source on a row bound to every address gives that
source, unchecked, to a remote of its family. -/
theorem ends_of_explicit_unchecked
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize}
    {source loc rem : addresses.Address} {sc : SourceCheck}
    (anyAddress : row.address = none) (named : to_.local = some source)
    (nonzero : (toAddress source).zero = false)
    (hEnds : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits =
      ok (.Ok (loc, rem, sc))) :
    loc = source ∧ rem = to_.remote.address ∧ sc = .Unchecked ∧
      same_family source to_.remote.address = ok true ∧
      row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 := by
  have hSrc := source_of_explicit_unchecked (refM := refM) (mutM := mutM) (refP := refP)
    (mutP := mutP) anyAddress nonzero
  rcases limits with ⟨lim4, lim6⟩
  unfold sockets.udp_calls.ends_of at hEnds
  by_cases hP : (row.port = 0#u16) || (to_.remote.port = 0#u16)
  · simp only [hP, ↓reduceIte] at hEnds; cases Library.ok_inj hEnds
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hEnds
    have hPorts : row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 := by simpa using hP
    cases hRem : to_.remote.address <;> cases source <;>
      simp only [hRem, named, lift, Std.bind_ok, hSrc, uncurry_apply_pair] at hEnds <;>
      (split at hEnds; · cases Library.ok_inj hEnds) <;>
      (first
        | change (if size > lim4 then _ else _) = _ at hEnds
        | change (if size > lim6 then _ else _) = _ at hEnds) <;>
      (split at hEnds; · cases Library.ok_inj hEnds) <;>
      first
        | (obtain ⟨rfl, hTail⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
           obtain ⟨rfl, rfl⟩ := Prod.mk.inj hTail
           exact ⟨rfl, rfl, rfl, rfl, hPorts⟩)
        | cases Library.ok_inj hEnds

end Named

section Ends

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- The send names the unspecified address of the remote's family, on a socket that may not send
from it: the interface picks the source when the datagram goes. -/
structure UdpNamesEvery (row : Socket M P) (to_ : sockets.udp.UdpTo) : Prop where
  named : to_.local = some (udpZeroLike to_.remote.address)
  ordinary : row.bootstrap = .Off

variable (refM mutM refP mutP) in
/-- The addresses and the source check native code finds under `limits` for a datagram of `size`
octets to `to_` from `row`, its source chosen when none is named. -/
def udpEndsFrom (st : Stack R MB) (row : Socket M P) (to_ : sockets.udp.UdpTo) (size : Usize)
    (limits : Usize × Usize) :
    Result (core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError) := do
  let to_ ← sockets.udp_calls.sourced st row.address to_
  sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits

variable {row : Socket M P} {size : Usize} {limits : Usize × Usize}
  {answer : core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError}

theorem udpEndsFrom_inv (run : udpEndsFrom refM mutM refP mutP st row asked size limits = ok answer) :
    ∃ to_, UdpSourced st row.address asked to_ ∧
      sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits = ok answer := by
  obtain ⟨to_, sourced, ends⟩ := Library.bind_ok_inv run
  exact ⟨to_, sourced_spec sourced, ends⟩

/-- For a send whose source is named, in the call or at bind. -/
theorem udpEndsFrom_named (source : asked.local ≠ none ∨ row.address ≠ none) :
    udpEndsFrom refM mutM refP mutP st row asked size limits =
      sockets.udp_calls.ends_of refM mutM refP mutP row asked size limits := by
  unfold udpEndsFrom
  rw [sourced_named source, Std.bind_ok]

/-- A send that names the unspecified address is judged as `ends_of` judges one that names none. -/
theorem udpEndsFrom_every (every : row.address = none) (names : UdpNamesEvery row asked) :
    udpEndsFrom refM mutM refP mutP st row asked size limits =
      sockets.udp_calls.ends_of refM mutM refP mutP row { asked with «local» := none } size limits := by
  obtain ⟨named, ordinary⟩ := names
  have zero4 : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  have zero6 : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
  rw [udpEndsFrom_named (.inl (by simp [named]))]
  unfold sockets.udp_calls.ends_of
  cases remote : asked.remote.address <;>
    simp [remote, named, udpZeroLike, every, Socket.source_of, ordinary, unspecified, lift, zero4, zero6]

end Ends

#print axioms sourced_spec
#print axioms udpEndsFrom_every

end StackGlue.Poll
