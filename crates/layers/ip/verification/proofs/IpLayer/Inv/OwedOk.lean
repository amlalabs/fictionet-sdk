import IpLayer.Inv.OwedMessage
import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Top.OwedHeader
import RfcFormIpHost

/-! # The frames the host owes are ready to go

Each has the octets a frame on the link needs (`OwedWire`). The rest of a datagram that has begun to leave keeps its next
hop, whatever the routes say by then (`Whole.OwedHop`). Every frame behind it goes to the first hop of its path
(`OwedFrameOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerSend

/-- What the octets of an owed frame say: it fits the link MTU `mtu` (an IPv6 one must also fit its path when it goes, `out`, or is
dropped, `outTooBig`), has TOS 0 and an `OwedHeader`, and when it is IPv4 it carries a datagram, whole or a fragment of one, with no
wrong option (`Clean4`). Its next hop is of its family. -/
structure OwedWire (mtu : Nat) (f : StackBoundary.Frame) : Prop where
  fits : f.bytes.length ≤ mtu
  tos : f.tos = 0
  header : OwedHeader f.bytes
  four : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false →
    (∃ d, ipv4Meaning f.bytes false true = some d) ∧ byteAt f.bytes 0 / 16 = 4 ∧ Clean4 f.bytes
  family : f.nextHop.length = 4 ↔ decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false

variable {mtu : Nat} {f : StackBoundary.Frame}

theorem OwedWire.goes4 (wire : OwedWire mtu f) (four : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false)
    (hop : U32) :
    OwedWire mtu { f with nextHop := natBytes 4 hop.val } :=
  { wire with family := iff_of_true (by simp) four }

theorem OwedWire.goes6 (wire : OwedWire mtu f) (six : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true)
    (hop : U128) :
    OwedWire mtu { f with nextHop := natBytes 16 hop.val } :=
  { wire with family := iff_of_false (by simp) (by simp [six]) }

/-- An owed frame of a datagram that has not begun to leave is ready for `Whole.Step.out`: its next hop is a valid `FirstHop` with
`CacheAfterSend` preserving `PathsInv c redir` from any `PathsInv c redir` state. -/
def OwedFrameOk (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (f : StackBoundary.Frame) : Prop :=
  let is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
  let k := if is6 then Whole.key6 f.bytes else Whole.key4 f.bytes
  OwedWire c.mtu.val f ∧ ∀ st, PathsInv c redir st → FirstHop (hostOf c e4 e6 g4 g6) st k f.nextHop ∧
    ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k f.nextHop st' ∧ PathsInv c redir st'

/-- RFC 1122 3.3.6 allows the hop of a frame that is ready to go. -/
theorem OwedFrameOk.legal {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} (ok : OwedFrameOk c e4 e6 g4 g6 redir f) {st : HostPaths}
        (paths : PathsInv c redir st) :
    LinkBroadcastLegal (hostOf c e4 e6 g4 g6) (frameKey f) f.nextHop :=
  (ok.2 st paths).1.legal

/-- The frames owed are ready to go. The hop of each is one that RFC 1122 3.3.6 allows, that of the rest of a begun datagram too. -/
structure OwedOk (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (owed : List StackBoundary.Frame) : Prop where
  wire : ∀ f ∈ owed, OwedWire c.mtu.val f
  legal : ∀ f ∈ owed, LinkBroadcastLegal (hostOf c e4 e6 g4 g6) (frameKey f) f.nextHop
  ready : ∀ f ∈ owed.dropWhile laterFragment, OwedFrameOk c e4 e6 g4 g6 redir f

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {redir : Option (U32 × U32 × U8 × U32)} {owed kept : List StackBoundary.Frame}

theorem OwedOk.nil : OwedOk c e4 e6 g4 g6 redir [] := ⟨nofun, nofun, nofun⟩

private theorem dropWhile_subset {p : StackBoundary.Frame → Bool} (sub : kept.Sublist owed) :
    kept.dropWhile p ⊆ owed.dropWhile p := by
  induction sub with
  | slnil => exact List.Subset.refl _
  | @cons kept owed f sub ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih
    · exact ((List.dropWhile_sublist _).trans (sub.cons f)).subset
  | @cons_cons kept owed f sub ih =>
    rw [List.dropWhile_cons, List.dropWhile_cons]
    split
    · exact ih
    · exact (sub.cons_cons f).subset

/-- What is left of the frames owed is ready too. -/
theorem OwedOk.left (ok : OwedOk c e4 e6 g4 g6 redir owed) (sub : kept.Sublist owed) : OwedOk c e4 e6 g4 g6 redir kept :=
  ⟨fun f there => ok.wire f (sub.subset there), fun f there => ok.legal f (sub.subset there),
    fun f there => ok.ready f (dropWhile_subset sub there)⟩

/-- So are frames that come behind. -/
theorem OwedOk.append (ok : OwedOk c e4 e6 g4 g6 redir owed) {st : HostPaths} (paths : PathsInv c redir st)
    {new : List StackBoundary.Frame} (fresh : ∀ f ∈ new, OwedFrameOk c e4 e6 g4 g6 redir f) : OwedOk c e4 e6 g4 g6 redir
        (owed ++ new) := by
  refine ⟨fun f there => (List.mem_append.mp there).elim (ok.wire f) fun there => (fresh f there).1,
    fun f there => (List.mem_append.mp there).elim (ok.legal f) fun there => (fresh f there).legal paths, fun f there => ?_⟩
  rw [List.dropWhile_append] at there
  split at there
  · exact fresh f ((List.dropWhile_sublist _).subset there)
  · exact (List.mem_append.mp there).elim (ok.ready f) (fresh f)

/-- The frame that stands first goes by the hop it has. When its datagram had begun to leave, the routes stay as they are. -/
theorem OwedOk.head {rest : List StackBoundary.Frame} (ok : OwedOk c e4 e6 g4 g6 redir (f :: rest)) {st : HostPaths}
    (paths : PathsInv c redir st) :
    let k := if decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) then Whole.key6 f.bytes else Whole.key4 f.bytes
    OwedHop (hostOf c e4 e6 g4 g6) (FirstHop (hostOf c e4 e6 g4 g6) st k) (laterFragment f) f f.nextHop ∧ ∃ st',
      (if laterFragment f then st' = st else CacheAfterSend (hostOf c e4 e6 g4 g6) st k f.nextHop st') ∧
      PathsInv c redir st' ∧ st'.paths = st.paths := by
  cases later : laterFragment f
  · obtain ⟨hop, st', cache, kept⟩ := (ok.ready f (by simp [later])).2 st paths
    exact ⟨hop, st', cache, kept, cache.2.2.1⟩
  · exact ⟨⟨rfl, ok.legal f (.head _)⟩, st, rfl, paths, rfl⟩

end IpLayerSend
