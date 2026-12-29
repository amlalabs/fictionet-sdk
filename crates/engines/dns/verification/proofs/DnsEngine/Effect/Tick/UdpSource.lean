import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Tick.Fits

/-! # `Dns::udp_source`, the one place proofs read it

`udp_source slot server id port` picks the local endpoint a UDP query with
ID `id` from local port `port` toward server `server` of the lookup in slot
`slot` goes out from: the first configured source that `fits` the server
and its wanted source address, with port `port`, whose route is `fresh` for
`id`; `none` when the server index is past the server table or no source
qualifies. `udp_source_effect` states a run as `UdpSourceRun`.

This file is the only one that unfolds `tick.Dns.udp_source`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib Loop
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- Source `i` is passed over for the server `remote` with wanted source
address `wanted`: past the sources array, it does not fit, or its route is
not fresh for `id`. -/
inductive UdpSourceSkip (s : Dns L S A C Q P X) (id port : U16) (remote : Endpoint)
    (wanted : Address) (i : Usize) : Prop
  | far (past : ¬ i.val < P.val)
  | misfit {e : Endpoint} (read : Array.index_usize s.config.sources i = ok e)
      (fit : tick.fits e remote wanted = ok false)
  | stale {e : Endpoint} (read : Array.index_usize s.config.sources i = ok e)
      (fit : tick.fits e remote wanted = ok true)
      (fresh : tick.Dns.fresh s (.Udp { e with port := port } remote) id = ok false)

/-- Source `i` is taken: it fits and its route, with port `port`, is fresh. -/
private inductive UdpSourceHit (s : Dns L S A C Q P X) (id port : U16) (remote : Endpoint)
    (wanted : Address) : Usize → Option Route → Prop
  | mk {i : Usize} {e : Endpoint} (read : Array.index_usize s.config.sources i = ok e)
      (fit : tick.fits e remote wanted = ok true)
      (fresh : tick.Dns.fresh s (.Udp { e with port := port } remote) id = ok true) :
      UdpSourceHit s id port remote wanted i (some (.Udp { e with port := port } remote))

/-- What a run of `udp_source` answered. -/
inductive UdpSourceRun (s : Dns L S A C Q P X) (slot server : Usize) (id port : U16) :
    Option Route → Prop
  /-- The server index is past the server table. -/
  | far (past : ¬ server.val < S.val) : UdpSourceRun s slot server id port none
  /-- Source `i` is the first that fits and is fresh. -/
  | found {row : Pending S A} {remote : Endpoint} {wanted : Address} {i : Usize} {e : Endpoint}
      (below_S : server.val < S.val) (read : Array.index_usize s.lookups.rows slot = ok row)
      (toward : Array.index_usize row.request.servers server = ok remote)
      (want : Array.index_usize row.request.sources server = ok wanted)
      (below : i.val < s.config.source_count.val)
      (src : Array.index_usize s.config.sources i = ok e)
      (fit : tick.fits e remote wanted = ok true)
      (fresh : tick.Dns.fresh s (.Udp { e with port := port } remote) id = ok true)
      (before : ∀ j : Usize, j.val < i.val → UdpSourceSkip s id port remote wanted j) :
      UdpSourceRun s slot server id port (some (.Udp { e with port := port } remote))
  /-- Every source is passed over. -/
  | none {row : Pending S A} {remote : Endpoint} {wanted : Address}
      (below_S : server.val < S.val) (read : Array.index_usize s.lookups.rows slot = ok row)
      (toward : Array.index_usize row.request.servers server = ok remote)
      (want : Array.index_usize row.request.sources server = ok wanted)
      (all : ∀ j : Usize, j.val < s.config.source_count.val →
        UdpSourceSkip s id port remote wanted j) :
      UdpSourceRun s slot server id port none

private theorem udp_source_loop_iff (s : Dns L S A C Q P X) (id port : U16) (remote : Endpoint)
    (wanted : Address) (start : Usize) (r : Option Route) :
    tick.Dns.udp_source_loop s.now s.connection_count s.opening_count s.client_credits s.draw
        s.server_idle s.output s.config s.lookups.rows s.lookups.order s.lookups.count s.rtts
        s.connections s.opening id port remote wanted start = ok r ↔
      LoopFirst s.config.source_count (UdpSourceSkip s id port remote wanted)
        (UdpSourceHit s id port remote wanted) none start r := by
  apply loopSearch_iff (fun i => tick.Dns.udp_source_loop s.now s.connection_count
    s.opening_count s.client_credits s.draw s.server_idle s.output s.config s.lookups.rows
    s.lookups.order s.lookups.count s.rtts s.connections s.opening id port remote wanted i)
  · intro i r hge
    have hn : ¬ i < s.config.source_count := by scalar_tac
    conv_lhs => unfold tick.Dns.udp_source_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < s.config.source_count := by scalar_tac
    conv_lhs => unfold tick.Dns.udp_source_loop
    simp only [hl, ↓reduceIte]
    by_cases hP : i < P
    · obtain ⟨e, he⟩ := loopIndex_ok s.config.sources i (by scalar_tac)
      simp only [hP, ↓reduceIte, he, bind_ok]
      constructor
      · intro h
        obtain ⟨b, hb, h⟩ := bind_ok_inv h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            rw [← ok_inj h]
            exact Or.inl (.mk he hb hb1)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at h
            exact Or.inr ⟨.stale he hb hb1, h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at h
          exact Or.inr ⟨.misfit he hb, h⟩
      · rintro (hit | ⟨sk, h⟩)
        · cases hit with
          | mk read fit fresh =>
            rw [he] at read; cases ok_inj read
            rw [fit, bind_ok]
            simp only [↓reduceIte]
            rw [fresh, bind_ok]
            simp only [↓reduceIte]
        · cases sk with
          | far past => exact absurd (by scalar_tac) past
          | misfit read fit =>
            rw [he] at read; cases ok_inj read
            rw [fit, bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok]
            exact h
          | stale read fit fresh =>
            rw [he] at read; cases ok_inj read
            rw [fit, bind_ok]
            simp only [↓reduceIte]
            rw [fresh, bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok]
            exact h
    · simp only [hP, ↓reduceIte, inc, bind_ok]
      constructor
      · intro h; exact Or.inr ⟨.far (by scalar_tac), h⟩
      · rintro (hit | ⟨-, h⟩)
        · cases hit with
          | mk read => exact absurd (by have := loopIndex_lt read; scalar_tac) hP
        · exact h

private theorem run_of_udp_source {s : Dns L S A C Q P X} {slot server : Usize} {id port : U16}
    {r : Option Route} (h : tick.Dns.udp_source s slot server id port = ok r) :
    UdpSourceRun s slot server id port r := by
  unfold tick.Dns.udp_source at h
  by_cases hS : server.val < S.val
  · have hn : ¬ server >= S := by scalar_tac
    simp only [hn, ↓reduceIte] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    obtain ⟨remote, toward, h⟩ := bind_ok_inv h
    obtain ⟨wanted, want, h⟩ := bind_ok_inv h
    rw [udp_source_loop_iff] at h
    cases h with
    | hit _ below before hit =>
      cases hit with
      | mk src fit fresh =>
        exact .found hS read toward want below src fit fresh
          (fun j hj => before j (Nat.zero_le _) hj)
    | none all => exact .none hS read toward want (fun j hj => all j (Nat.zero_le _) hj)
  · have hn : server >= S := by scalar_tac
    simp only [hn, ↓reduceIte] at h
    rw [← ok_inj h]; exact .far hS

private theorem udp_source_of_run {s : Dns L S A C Q P X} {slot server : Usize} {id port : U16}
    {r : Option Route} (run : UdpSourceRun s slot server id port r) :
    tick.Dns.udp_source s slot server id port = ok r := by
  unfold tick.Dns.udp_source
  cases run with
  | far past =>
    have hn : server >= S := by scalar_tac
    simp only [hn, ↓reduceIte]
  | found below_S read toward want below src fit fresh before =>
    have hn : ¬ server >= S := by scalar_tac
    simp only [hn, ↓reduceIte, read, toward, want, bind_ok]
    rw [udp_source_loop_iff]
    exact .hit (Nat.zero_le _) below (fun j _ hj => before j hj) (.mk src fit fresh)
  | none below_S read toward want all =>
    have hn : ¬ server >= S := by scalar_tac
    simp only [hn, ↓reduceIte, read, toward, want, bind_ok]
    rw [udp_source_loop_iff]
    exact .none (fun j _ hj => all j hj)

/-- The effect lemma of `Dns::udp_source`. -/
theorem udp_source_effect (s : Dns L S A C Q P X) (slot server : Usize) (id port : U16)
    (r : Option Route) :
    tick.Dns.udp_source s slot server id port = ok r ↔ UdpSourceRun s slot server id port r :=
  ⟨run_of_udp_source, udp_source_of_run⟩

/-- The UDP route `route` a run of `udp_source` answered: from `loc`, with
port `port`, toward `rem`, the two of one family, fresh for `id`. -/
structure UdpSourceAt (s : Dns L S A C Q P X) (id port : U16) (route : Route) (loc rem : Endpoint) :
    Prop where
  route_eq : route = .Udp loc rem
  port_eq : loc.port = port
  family : EndpointsProofs.isV4 loc.address = EndpointsProofs.isV4 rem.address
  fresh : tick.Dns.fresh s route id = ok true

/-- A route `udp_source` picks is a UDP route from a source with port
`port`, of the server's family and fresh for `id`. -/
theorem UdpSourceRun.some {s : Dns L S A C Q P X} {slot server : Usize} {id port : U16}
    {route : Route} (run : UdpSourceRun s slot server id port (some route)) :
    ∃ loc rem, UdpSourceAt s id port route loc rem := by
  match run with
  | .found (fit := fit) (fresh := fresh) .. =>
    exact ⟨_, _, {
      route_eq := rfl
      port_eq := rfl
      family := fits_family fit
      fresh := fresh }⟩

end DnsEffect.Tick
