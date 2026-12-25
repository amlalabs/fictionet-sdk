import FictionetStack.Groups.sockets_udp_calls_sourced
import FictionetStack.Groups.sockets_udp_calls_ends_of
import IpLayer.Top.Routes.SelectSource4Loop
import IpLayer.Top.Routes.Source6
import StackProofs.Effect.Tx.Memory
import UdpLayer.Top.Address

/-! # The source of a send that leaves it to the host

`sourced` fills in the source of a send that leaves it to the host (`udpSourceLeft`): the address IP
answers for that destination, of those the host holds at the call. `UdpSourced` says which send it
gives back.

Only this file unfolds `sockets.udp_calls.sourced` and the three functions it calls. -/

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

def udpSameFamily : addresses.Address → addresses.Address → Prop
  | .V4 _, .V4 _ | .V6 _, .V6 _ => True
  | _, _ => False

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

/-- The source the call names. Naming `::` names none (RFC 3542 6.2). -/
def udpNamed (asked : sockets.udp.UdpTo) : Option addresses.Address :=
  match asked.local, asked.remote.address with
  | some (.V6 a), .V6 _ => if core.num.U128.from_be_bytes a = 0#u128 then none else some (.V6 a)
  | source, _ => source

/-- What the call names, it says. -/
theorem udpNamed_some {asked : sockets.udp.UdpTo} {source : addresses.Address} (names : udpNamed asked = some source) :
    asked.local = some source := by
  unfold udpNamed at names
  split at names
  · split at names <;> simp_all
  · exact names

/-- What is left of a named source names the same. -/
theorem udpNamed_named (asked : sockets.udp.UdpTo) : udpNamed { asked with «local» := udpNamed asked } = udpNamed asked := by
  obtain ⟨⟨remote, port⟩, source⟩ := asked
  rcases remote with _ | _ <;> rcases source with _ | _ | _ <;> try rfl
  simp only [udpNamed]
  split <;> simp_all

/-- An address of its own is named. -/
theorem udpNamed_specified {asked : sockets.udp.UdpTo} {source : addresses.Address} (names : asked.local = some source)
    (specified : (toAddress source).zero = false) : udpNamed asked = some source := by
  obtain ⟨⟨remote, port⟩, _⟩ := asked
  obtain rfl := names
  cases source <;> cases remote <;> simp_all [udpNamed, UdpLayerTop.toAddress_v6_zero]

/-- Whether the send of a socket bound to `bound`, with the bootstrap permission `permission`, leaves its
source to the host: neither the call nor the socket names one, or the call names 0.0.0.0 without the
permission. -/
def udpSourceLeft (bound : Option addresses.Address) (permission : Bootstrap) (asked : sockets.udp.UdpTo) : Bool :=
  match udpNamed asked, asked.remote.address, permission with
  | some (.V4 a), .V4 _, .Off => decide (core.num.U32.from_be_bytes a = 0#u32)
  | some _, _, _ => false
  | none, _, _ => bound.isNone

/-- The send `sourced` gives back for the send `asked`. -/
inductive UdpSourced (st : Stack R MB) (bound : Option addresses.Address) (permission : Bootstrap)
    (asked : sockets.udp.UdpTo) : sockets.udp.UdpTo → Prop
  /-- The call or the socket names a source. -/
  | named (source : udpSourceLeft bound permission asked = false) :
      UdpSourced st bound permission asked { asked with «local» := udpNamed asked }
  /-- The host has an address for the destination. -/
  | chosen {source : addresses.Address} (left : udpSourceLeft bound permission asked = true)
      (picked : UdpSourceFor st asked.remote.address (some source)) :
      UdpSourced st bound permission asked { asked with «local» := some source }
  /-- The host has none. -/
  | nothing (left : udpSourceLeft bound permission asked = true) (picked : UdpSourceFor st asked.remote.address none) :
      UdpSourced st bound permission asked { asked with «local» := udpNamed asked }

variable {st : Stack R MB} {bound : Option addresses.Address} {permission : Bootstrap}
  {asked to_ : sockets.udp.UdpTo}

private theorem named_eq (asked : sockets.udp.UdpTo) : sockets.udp_calls.named asked = ok (udpNamed asked) := by
  obtain ⟨⟨remote, port⟩, source⟩ := asked
  rcases remote with r | r <;> rcases source with _ | a | a <;>
    simp only [sockets.udp_calls.named, udpNamed, lift, Std.bind_ok]
  split <;> rfl

private theorem left_eq : sockets.udp_calls.left_to_host bound permission { asked with «local» := udpNamed asked } =
    ok (udpSourceLeft bound permission asked) := by
  unfold sockets.udp_calls.left_to_host udpSourceLeft
  rcases udpNamed asked with _ | a | a <;> rcases asked.remote.address with r | r <;> cases permission <;>
    simp [lift]

private theorem chosen_iff {remote : addresses.Address} {source : Option addresses.Address} :
    sockets.udp_calls.chosen st remote = ok source ↔ UdpSourceFor st remote source := by
  unfold sockets.udp_calls.chosen UdpSourceFor
  cases remote <;> simp only [lift, Std.bind_ok] <;> constructor
  all_goals first
    | intro run
      obtain ⟨answer, asks, run⟩ := Library.bind_ok_inv run
      refine ⟨answer, asks, ?_⟩
      cases answer <;> exact (Library.ok_inj run).symm
    | rintro ⟨answer, asks, rfl⟩
      rw [asks, Std.bind_ok]
      cases answer <;> rfl

/-- `sourced`, exactly. -/
theorem sourced_iff : sockets.udp_calls.sourced st bound permission asked = ok to_ ↔
    UdpSourced st bound permission asked to_ := by
  unfold sockets.udp_calls.sourced
  simp only [named_eq, left_eq, Std.bind_ok]
  constructor
  · intro run
    split at run
    next left =>
      obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
      have picked := chosen_iff.mp picked
      cases source <;> obtain rfl := Library.ok_inj run
      · exact .nothing left picked
      · exact .chosen left picked
    next own =>
      obtain rfl := Library.ok_inj run
      exact .named (Bool.eq_false_iff.mpr own)
  · intro sourced
    cases sourced with
    | named own => rw [own]; rfl
    | chosen left picked | nothing left picked => simp only [left, ↓reduceIte, chosen_iff.mpr picked, Std.bind_ok]

/-- `sourced` returns while IP's configured addresses fit their places. -/
theorem sourced_returns (small : st.ip.host.six.len.val ≤ 8) (bound : Option addresses.Address)
    (permission : Bootstrap) (asked : sockets.udp.UdpTo) :
    ∃ to_, sockets.udp_calls.sourced st bound permission asked = ok to_ := by
  have picks : ∃ source, UdpSourceFor st asked.remote.address source := by
    unfold UdpSourceFor
    split
    · obtain ⟨answer, run, _⟩ := IpLayerRoutes.select_source4_rfc (Array.to_slice st.ip.host.v4) st.ip.host.v4_len _
      exact ⟨_, answer, run, rfl⟩
    · obtain ⟨answer, run, _⟩ := IpLayerRoutes.source_for6_spec (mem := ipMem R MB) (h := st.ip.host) rfl small _
      exact ⟨_, answer, run, rfl⟩
  obtain ⟨source, picked⟩ := picks
  cases left : udpSourceLeft bound permission asked with
  | false => exact ⟨_, sourced_iff.mpr (.named left)⟩
  | true =>
    cases source with
    | none => exact ⟨_, sourced_iff.mpr (.nothing left picked)⟩
    | some => exact ⟨_, sourced_iff.mpr (.chosen left picked)⟩

/-- A source that is an address of its own is named, and stays. -/
theorem sourced_specified {source : addresses.Address} (names : asked.local = some source)
    (specified : (toAddress source).zero = false) :
    sockets.udp_calls.sourced st bound permission asked = ok asked := by
  have named := udpNamed_specified names specified
  have own : udpSourceLeft bound permission asked = false := by
    unfold udpSourceLeft
    rw [named]
    cases source with
    | V4 a => split <;> simp_all [UdpLayerTop.toAddress_v4_zero]
    | V6 => rfl
  have run := sourced_iff.mpr (UdpSourced.named (st := st) own)
  rwa [named, ← names] at run

theorem UdpSourced.remote (sourced : UdpSourced st bound permission asked to_) : to_.remote = asked.remote := by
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
theorem UdpSourced.zero_asked (sourced : UdpSourced st bound permission asked to_) {loc : addresses.Address}
    (is_ : to_.local = some loc) (zero : (toAddress loc).zero = true) : asked.local = some loc := by
  cases sourced with
  | named | nothing => exact udpNamed_some is_
  | chosen _ picked =>
    obtain rfl := Option.some.inj is_
    rw [picked.nonzero] at zero
    cases zero

/-- The source a send names stays, or it is the unspecified address of the remote's family. -/
theorem UdpSourced.named_family (sourced : UdpSourced st bound permission asked to_) {source : addresses.Address}
    (names : asked.local = some source) :
    udpSameFamily source asked.remote.address ∨ to_.remote = asked.remote ∧ to_.local = some source := by
  obtain ⟨⟨remote, port⟩, _⟩ := asked
  obtain rfl := names
  cases source <;> cases remote <;> try exact .inl trivial
  all_goals
    cases sourced with
    | named | nothing => exact .inr ⟨rfl, rfl⟩
    | chosen left => simp [udpSourceLeft, udpNamed] at left

/-- A send that names no source, from a socket bound to an address, still names none. -/
theorem UdpSourced.bound_unnamed (sourced : UdpSourced st bound permission asked to_) (unnamed : asked.local = none)
    (own : bound.isNone = false) : to_.local = none := by
  cases sourced <;> simp_all [udpSourceLeft, udpNamed]

/-- An IPv4 address stays in a send of a socket that holds the permission. -/
theorem UdpSourced.permitted (sourced : UdpSourced st bound .Acquiring asked to_) {a : Std.Array U8 4#usize}
    (names : asked.local = some (.V4 a)) : to_ = asked := by
  obtain ⟨⟨remote, port⟩, _⟩ := asked
  obtain rfl := names
  cases sourced with
  | named => cases remote <;> rfl
  | chosen left | nothing left => cases remote <;> simp [udpSourceLeft, udpNamed] at left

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

variable (refM mutM refP mutP) in

/-- The addresses and the source check native code finds under `limits` for a datagram of `size`
octets to `to_` from `row`, its source chosen when it is left to the host. -/
def udpEndsFrom (st : Stack R MB) (row : Socket M P) (to_ : sockets.udp.UdpTo) (size : Usize)
    (limits : Usize × Usize) :
    Result (core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError) := do
  let to_ ← sockets.udp_calls.sourced st row.address row.bootstrap to_
  sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits

variable {row : Socket M P} {size : Usize} {limits : Usize × Usize}
  {answer : core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError}

theorem udpEndsFrom_inv (run : udpEndsFrom refM mutM refP mutP st row asked size limits = ok answer) :
    ∃ to_, UdpSourced st row.address row.bootstrap asked to_ ∧
      sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits = ok answer := by
  obtain ⟨to_, sourced, ends⟩ := Library.bind_ok_inv run
  exact ⟨to_, sourced_iff.mp sourced, ends⟩

/-- For a send that names an address of its own. -/
theorem udpEndsFrom_specified {source : addresses.Address} (names : asked.local = some source)
    (specified : (toAddress source).zero = false) :
    udpEndsFrom refM mutM refP mutP st row asked size limits =
      sockets.udp_calls.ends_of refM mutM refP mutP row asked size limits := by
  unfold udpEndsFrom
  rw [sourced_specified names specified, Std.bind_ok]

/-- For a send left to the host: the source the host answers is judged as if the call had named it. -/
theorem udpEndsFrom_chosen {source : addresses.Address} (left : udpSourceLeft row.address row.bootstrap asked = true)
    (picked : UdpSourceFor st asked.remote.address (some source)) :
    udpEndsFrom refM mutM refP mutP st row asked size limits =
      sockets.udp_calls.ends_of refM mutM refP mutP row { asked with «local» := some source } size limits := by
  unfold udpEndsFrom
  rw [sourced_iff.mpr (.chosen left picked), Std.bind_ok]

end Ends

end StackGlue.Poll
