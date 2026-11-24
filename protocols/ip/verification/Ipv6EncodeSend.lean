import Ipv6EncodeWalk

/-! # What `ipv6::valid` decides, over the headers it is given

`ipv6::valid` walks the headers the encoder wrote and decides whether a node
may send the packet. This file says what it decides in terms of the headers
`hs` (each with its data) and the octets `body` after them: `hdrsSeen` is
its walk over the headers (`ipv6::headers_valid`), `TailSendable` its check
of what follows them (`ipv6::tail_valid`), and `Sendable` the whole
decision. The theorems that tie these to `rfc/ip` are in `Ipv6EncodeSound`
(every packet `Sendable` describes is an encoding, `Ipv6Encodes`) and
`Ipv6EncodeComplete` (every encoding is `Sendable`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeSend

open Ipv6EncodeDefs Ipv6EncodeWalk

/-- Nothing seen yet. -/
def seen0 : ipv6.Seen :=
  { alert := false, rsvp := false, jumbo := false, fragment := false, fragment_data := false }

open Classical in
/-- `ipv6::header_valid` over the header `h` with data `d` at `pos`, the first
of its chain when `first` and the last when `last`, `body` after the chain,
in a packet whose Payload Length field is `field` and whose payload is
`payload` octets, for the node `cfg`, after headers that held `s`. -/
noncomputable def hdrSeen (cfg : Ipv6Config) (field payload pos : Nat) (first last : Bool)
    (h : ip.Extension) (d body : Bytes) (s : ipv6.Seen) : Option ipv6.Seen :=
  match h with
  | .HopByHop .. =>
    if first = true ∧ (walkOptions cfg true pos field (pos + 2) d).stop = none ∧
        (walkOptions cfg true pos field (pos + 2) d).soft = [] ∧
        OptsSendable payload s (walkOptions cfg true pos field (pos + 2) d).options then
      some (seenAfter s (walkOptions cfg true pos field (pos + 2) d).options)
    else none
  | .DestinationOptions .. =>
    if (walkOptions cfg false pos field (pos + 2) d).stop = none ∧
        (walkOptions cfg false pos field (pos + 2) d).soft = [] ∧
        OptsSendable payload s (walkOptions cfg false pos field (pos + 2) d).options then
      some (seenAfter s (walkOptions cfg false pos field (pos + 2) d).options)
    else none
  | .Routing _ _ sl _ => if sl.val = 0 then some s else none
  | .Fragment nh o m _ =>
    if payload ≤ 65535 ∧ ¬ (o.val = 0 ∧ nh.val = 0) ∧
        (¬ (o.val = 0 ∧ m = false) → last = true ∧ ¬ (m = true ∧ body.length % 8 ≠ 0) ∧
          (pos - 40) + 8 * o.val + body.length ≤ 65535 ∧
          (o.val = 0 → chainComplete cfg nh.val body = true)) then
      some { s with fragment := true, fragment_data := decide (¬ (o.val = 0 ∧ m = false)) }
    else none
  | .Authentication .. => none

/-- `ipv6::headers_valid`: each header in turn, as `hdrSeen` asks. -/
noncomputable def hdrsSeen (cfg : Ipv6Config) (field payload : Nat) (body : Bytes) :
    Nat → Bool → ipv6.Seen → List (ip.Extension × Bytes) → Option ipv6.Seen
  | _, _, s, [] => some s
  | pos, first, s, (h, d) :: rest =>
    match hdrSeen cfg field payload pos first rest.isEmpty h d body s with
    | none => none
    | some s' => hdrsSeen cfg field payload body (pos + (headerOctets h d).length) false s' rest

/-- `ipv6::tail_valid`: what follows the chain, named `nh`, its headers
holding `s`: no further extension header; No Next Header; an Authentication
Header or ESP as a sender writes it; or an upper-layer protocol the node
handles, RSVP with a Router Alert for RSVP. -/
def TailSendable (cfg : Ipv6Config) (nh : Nat) (body : Bytes) (s : ipv6.Seen) : Prop :=
  nh ≠ 0 ∧ nh ≠ 43 ∧ nh ≠ 44 ∧ nh ≠ 60 ∧
  (nh = 59 ∨ (nh = 51 ∧ ∃ a, AhEncodes true a body) ∨ (nh = 50 ∧ ∃ e, EspEncodes e body) ∨
   (nh ≠ 59 ∧ nh ≠ 51 ∧ nh ≠ 50 ∧ (nh = 58 ∨ cfg.recognizesUpper nh = true) ∧
     (nh = 46 → s.rsvp = true)))

/-- `ipv6::valid`: the packet with the Payload Length field `field`, a payload
of `payload` octets, the headers `hs` (the first named `nh`) and `body` may
be sent to the node `cfg`. -/
def Sendable (cfg : Ipv6Config) (field payload nh : Nat) (hs : List (ip.Extension × Bytes))
    (body : Bytes) : Prop :=
  ∃ s, hdrsSeen cfg field payload body 40 true seen0 hs = some s ∧
    (s.fragment_data = false → TailSendable cfg (after nh hs) body s) ∧
    (65535 < payload → s.jumbo = true ∧ s.fragment = false ∧
      ¬ (after nh hs = 51 ∧ chainHasFragment 51 body = true))

/-- The first Jumbo Payload option of a list of options. -/
def firstJumbo : List Ipv6Option → Option (BitVec 32)
  | [] => none
  | .jumboPayload l :: _ => some l
  | _ :: rest => firstJumbo rest

/-- Where the walk over a chain that ends at `pos` stops: at a fragment's data,
No Next Header, an Authentication Header or ESP, or an upper-layer header. -/
def tailAt (nh pos : Nat) (fragmentData : Bool) : Ipv6Tail :=
  if fragmentData then .fragmentData pos
  else if nh = 59 then .noNext pos
  else if nh = 51 ∨ nh = 50 then .ipsec nh pos
  else .upper nh pos

/-! ## The walk over a sendable chain -/

theorem seenAfter_fragment_data : ∀ (s : ipv6.Seen) (os : List Ipv6Option),
    (seenAfter s os).fragment_data = s.fragment_data ∧ (seenAfter s os).fragment = s.fragment := by
  intro s os
  induction os generalizing s with
  | nil => simp [seenAfter]
  | cons o rest ih =>
    cases o <;> simp only [seenAfter] <;> exact ih _

theorem tailOk_of_sendable (cfg : Ipv6Config) (nh pos : Nat) (body : Bytes) (s : ipv6.Seen)
    (h : TailSendable cfg nh body s) : TailOk cfg nh pos body (tailAt nh pos false) := by
  obtain ⟨n0, n43, n44, n60, alt⟩ := h
  refine ⟨n0, n43, n44, n60, ?_⟩
  rcases alt with e | ⟨e, a, ha⟩ | ⟨e, x, hx⟩ | ⟨e59, e51, e50, hu, -⟩
  · subst e; left; simp [tailAt]
  · subst e
    right; left
    refine ⟨rfl, ?_, by simp [tailAt]⟩
    rw [ha.1]; rfl
  · subst e
    right; right; left
    refine ⟨rfl, ?_, by simp [tailAt]⟩
    rw [hx.1]; rfl
  · right; right; right
    exact ⟨e59, e51, e50, hu, by simp [tailAt, e59, e51, e50]⟩

/-- A chain `ipv6::headers_valid` takes, with what follows it, is a chain the
walk goes through without a stop and without a soft error, ending where
`tailAt` says. -/
theorem chainOk_of_seen (cfg : Ipv6Config) (field payload : Nat) (body : Bytes) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos nh : Nat) (first : Bool) (s0 s : ipv6.Seen),
      Linked nh hs → (∀ x ∈ hs, Shaped x.1 x.2) →
      hdrsSeen cfg field payload body pos first s0 hs = some s →
      s0.fragment_data = false →
      (s.fragment_data = false → TailSendable cfg (after nh hs) body s) →
      ChainOk cfg payload field body
          (tailAt (after nh hs) (pos + (chainOctets hs).length) s.fragment_data) pos nh first hs ∧
        softs cfg field body pos hs = [] := by
  intro hs
  induction hs with
  | nil =>
    intro pos nh first s0 s _ _ hseen hfd htail
    simp only [hdrsSeen, Option.some.injEq] at hseen
    subst hseen
    simp only [ChainOk, chainOctets, List.length_nil, Nat.add_zero, after, softs, and_true]
    rw [hfd]
    exact tailOk_of_sendable cfg nh pos body s0 (htail hfd)
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos nh first s0 s hlink hshape hseen hfd htail
    obtain ⟨hk, hlink'⟩ := hlink
    have hsh : Shaped h d := hshape (h, d) (by simp)
    have hshape' : ∀ x ∈ rest, Shaped x.1 x.2 := fun x hx => hshape x (by simp [hx])
    simp only [hdrsSeen] at hseen
    cases hh : hdrSeen cfg field payload pos first rest.isEmpty h d body s0 with
    | none => rw [hh] at hseen; cases hseen
    | some s' =>
      rw [hh] at hseen
      simp only at hseen
      have hlen : (chainOctets ((h, d) :: rest)).length =
          (headerOctets h d).length + (chainOctets rest).length := by
        simp [chainOctets]
      simp only [after] at htail ⊢
      rw [hlen]
      cases h with
      | HopByHop nh' sp =>
        simp only [hdrSeen] at hh
        split at hh
        · rename_i hc
          obtain ⟨hfirst, hstop, hsoft, -⟩ := hc
          simp only [Option.some.injEq] at hh
          have hfd' : s'.fragment_data = false := by
            rw [← hh, (seenAfter_fragment_data _ _).1, hfd]
          obtain ⟨hok, hso⟩ := ih (pos + (headerOctets (.HopByHop nh' sp) d).length) nh'.val false
            s' s hlink' hshape' hseen hfd' htail
          refine ⟨⟨hk, hsh, ⟨hfirst, hstop⟩, ?_⟩, ?_⟩
          · simp only [fragData, Bool.false_eq_true, ↓reduceIte, namesOf]
            rw [← Nat.add_assoc]; exact hok
          · simp [softs, softOf, hsoft, hso]
        · cases hh
      | DestinationOptions nh' sp =>
        simp only [hdrSeen] at hh
        split at hh
        · rename_i hc
          obtain ⟨hstop, hsoft, -⟩ := hc
          simp only [Option.some.injEq] at hh
          have hfd' : s'.fragment_data = false := by
            rw [← hh, (seenAfter_fragment_data _ _).1, hfd]
          obtain ⟨hok, hso⟩ := ih (pos + (headerOctets (.DestinationOptions nh' sp) d).length)
            nh'.val false s' s hlink' hshape' hseen hfd' htail
          refine ⟨⟨hk, hsh, hstop, ?_⟩, ?_⟩
          · simp only [fragData, Bool.false_eq_true, ↓reduceIte, namesOf]
            rw [← Nat.add_assoc]; exact hok
          · simp [softs, softOf, hsoft, hso]
        · cases hh
      | Routing nh' rt sl sp =>
        simp only [hdrSeen] at hh
        split at hh
        · rename_i hc
          simp only [Option.some.injEq] at hh
          subst hh
          obtain ⟨hok, hso⟩ := ih (pos + (headerOctets (.Routing nh' rt sl sp) d).length)
            nh'.val false s0 s hlink' hshape' hseen hfd htail
          refine ⟨⟨hk, hsh, hc, ?_⟩, ?_⟩
          · simp only [fragData, Bool.false_eq_true, ↓reduceIte, namesOf]
            rw [← Nat.add_assoc]; exact hok
          · simp [softs, softOf, hso]
        · cases hh
      | Fragment nh' o m i =>
        simp only [hdrSeen] at hh
        split at hh
        · rename_i hc
          obtain ⟨hpl, hn0, hdata⟩ := hc
          simp only [Option.some.injEq] at hh
          by_cases hatom : o.val = 0 ∧ m = false
          · have hfd' : s'.fragment_data = false := by rw [← hh]; simp [hatom]
            obtain ⟨hok, hso⟩ := ih (pos + (headerOctets (.Fragment nh' o m i) d).length)
              nh'.val false s' s hlink' hshape' hseen hfd' htail
            have hfdh : fragData (.Fragment nh' o m i) = false := by
              simp [fragData, hatom.1, hatom.2]
            refine ⟨⟨hk, hsh, ⟨hpl, hn0, fun hna => absurd hatom hna⟩, ?_⟩, ?_⟩
            · simp only [hfdh, Bool.false_eq_true, ↓reduceIte, namesOf]
              rw [← Nat.add_assoc]; exact hok
            · have hm : ¬ m = true := by rw [hatom.2]; simp
              simp only [softs]
              rw [hso]
              simp [softOf, hm]
          · obtain ⟨hlast, hal, hlim, hcc⟩ := hdata hatom
            have hrest : rest = [] := by simpa using hlast
            subst hrest
            simp only [hdrsSeen, Option.some.injEq] at hseen
            subst hseen
            have hfd1 : s'.fragment_data = true := by rw [← hh]; simp [hatom]
            have hfdh : fragData (.Fragment nh' o m i) = true := by
              simp only [fragData]; cases m <;> simp_all
            have hd : d = [] := hsh.2
            subst hd
            have h8 : (headerOctets (.Fragment nh' o m i) []).length = 8 := by
              simp [headerOctets, FictionetSpec.Ip.Host.Witness.natBytes_length]
            refine ⟨⟨hk, hsh, ⟨hpl, hn0, fun _ => ⟨rfl, hal, hlim⟩⟩, ?_⟩, ?_⟩
            · simp only [hfdh, ↓reduceIte, hfd1, tailAt, chainOctets, List.length_nil, h8]
              simp
            · simp only [softs, softOf, List.isEmpty_nil, List.append_nil]
              by_cases h0 : o.val = 0
              · rw [if_f (by intro hc; rw [hcc h0] at hc; exact absurd hc.2.2.2 (by simp))]
              · rw [if_f (by intro hc; exact h0 hc.2.1)]
        · cases hh
      | Authentication _ _ _ _ => simp [hdrSeen] at hh

end Ipv6EncodeSend
