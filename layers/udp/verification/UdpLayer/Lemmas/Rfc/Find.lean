import UdpLayer.Lemmas.Rfc.Octets
import UdpLayer.Effect.Find

/-! # Finding the socket

`Takes` is the receive port of a socket taking an arrival (RFC 1122 3.2.1.3,
4.1.3.5; RFC 8085 5); `takes_spec`, `from_remote_spec` and `find_spec`
state `takes`, `from_remote` and `Udp::find` through it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The host address of a socket's local address. -/
def toAddress : fictionet_core.addresses.Address → Udp.Host.Address
  | .V4 x => .v4 (octs x.val) (by simp)
  | .V6 x => .v6 (octs x.val) (by simp)

theorem toAddress_octets (o : Option fictionet_core.addresses.Address) :
    (o.map toAddress).map Udp.Host.Address.octets = localOcts o := by
  rcases o with _ | ⟨_⟩ | ⟨_⟩ <;> rfl

/-- The socket at row `j` takes a datagram to `port` at `dest` from `src`,
port `sport`. -/
def Takes {M P : Type} (s : Socket M P) (port : U16)
    (dest : Option fictionet_core.addresses.Address) (src : fictionet_core.addresses.Address)
    (sport : U16) : Prop :=
  s.port = port ∧ port ≠ 0#u16 ∧ takes s.address dest = ok true ∧
    from_remote s.remote src sport = ok true

/-- A socket that takes the datagram is bound to its port. -/
theorem Takes.port_eq {M P : Type} {s : Socket M P} {port : U16}
    {dest : Option fictionet_core.addresses.Address} {src : fictionet_core.addresses.Address}
    {sport : U16} (h : Takes s port dest src sport) : s.port = port := h.1

/-- A socket that takes the datagram is bound to a port that is not zero. -/
theorem Takes.port_ne {M P : Type} {s : Socket M P} {port : U16}
    {dest : Option fictionet_core.addresses.Address} {src : fictionet_core.addresses.Address}
    {sport : U16} (h : Takes s port dest src sport) : port ≠ 0#u16 := h.2.1

/-- The remote a socket filters on, as the spec's receive port names it. -/
def remoteOf (r : Option (fictionet_core.addresses.Address × U16)) :
    Option (Udp.Host.Address × Nat) :=
  r.map (fun x => (toAddress x.1, x.2.val))

/-- A socket's remote `r` is `(a, pt)`, with the arrival's Source Port (not
zero) and source address. -/
structure RemoteIs (r : Option (fictionet_core.addresses.Address × U16))
    (src : fictionet_core.addresses.Address) (sport : U16)
    (a : fictionet_core.addresses.Address) (pt : U16) : Prop where
  /-- The remote is `(a, pt)`. -/
  remote : r = some (a, pt)
  /-- Its port is the Source Port. -/
  port : pt = sport
  /-- The Source Port is not zero. -/
  port_ne : sport ≠ 0#u16
  /-- Its address is the source's. -/
  addr : addrOcts a = addrOcts src

theorem from_remote_spec (r : Option (fictionet_core.addresses.Address × U16))
    (src : fictionet_core.addresses.Address) (sport : U16) :
    ∃ b, from_remote r src sport = ok b ∧
      (b = true ↔ (r = none ∨ ∃ a pt, RemoteIs r src sport a pt)) := by
  rcases r with _ | ⟨a, pt⟩
  · exact ⟨true, UdpEffect.from_remote_of_run .unconnected, by simp⟩
  · obtain ⟨b, hb, hbv⟩ := bound_to_spec (some a) src
    refine ⟨((pt = sport) && (sport != 0#u16)) && b,
      UdpEffect.from_remote_of_run (.connected hb), ?_⟩
    simp only [localOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or] at hbv
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, hbv, reduceCtorEq,
      false_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a, pt, { remote := rfl, port := h1, port_ne := h2, addr := h3 }⟩
    · rintro ⟨a', pt', hr⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr.remote)
      exact ⟨⟨hr.port, hr.port_ne⟩, hr.addr⟩

theorem takes_spec (a o : Option fictionet_core.addresses.Address) :
    ∃ b, takes a o = ok b ∧ (b = true ↔ (a = none ∨ localOcts a = o.map addrOcts)) := by
  rcases a with _ | x
  · exact ⟨true, UdpEffect.takes_of_run .wildcard, by simp⟩
  · rcases o with _ | d
    · exact ⟨false, UdpEffect.takes_of_run .no_specific, by simp [localOcts]⟩
    · obtain ⟨b, hb, hbv⟩ := bound_to_spec (some x) d
      exact ⟨b, UdpEffect.takes_of_run (.check hb), by rw [hbv]; simp⟩

/-- `find`'s loop from `at'` answered row `j`: at or after `at'`, below
`count`, a socket that takes the datagram. -/
structure Found (t : R) (port : U16) (dest : Option fictionet_core.addresses.Address)
    (src : fictionet_core.addresses.Address) (sport : U16) (count at' j : Usize) : Prop where
  /-- At or after where the loop started. -/
  from_at : at'.val ≤ j.val
  /-- Below the count. -/
  below : j.val < count.val
  /-- The row holds a socket that takes the datagram. -/
  takes : ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) ∧
    Takes s port dest src sport

theorem find_spec
    (self : Udp X M P R AD) (port : U16) (dest : Option fictionet_core.addresses.Address)
    (src : fictionet_core.addresses.Address) (sport : U16) (count : Usize)
    (hcount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok count)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o) :
    ∃ r, Udp.find mem self port dest src sport = ok r ∧
      match r with
      | some j => Found mem self.rows port dest src sport count 0#usize j
      | none => ∀ j : Usize, (0#usize).val ≤ j.val → j.val < count.val → ∀ s,
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some s) →
            ¬ Takes s port dest src sport := by
  obtain ⟨r, _, hloop⟩ := Loop.LoopSearchSteps.total (n := count)
    (Skip := UdpEffect.FindSkip mem self.rows port dest src sport)
    (Hit := UdpEffect.FindHit mem self.rows port dest src sport)
    (dflt := none) (start := 0#usize) (fun i _ _ => by
      obtain ⟨o, ho⟩ := hrow i
      rcases o with _ | s
      · exact Or.inr ⟨0, .empty ho⟩
      · obtain ⟨b, hb, -⟩ := takes_spec s.address dest
        obtain ⟨b1, hb1, -⟩ := from_remote_spec s.remote src sport
        have htr := UdpEffect.takes_to_run hb
        have hfr := UdpEffect.from_remote_to_run hb1
        cases hcond : (((s.port = port) && (port != 0#u16)) && b) && b1 with
        | true => exact Or.inl ⟨some i, _, .found ho htr hfr hcond⟩
        | false => exact Or.inr ⟨_, .mismatch ho htr hfr hcond⟩)
  refine ⟨r, UdpEffect.find_of_run (.mk hcount hloop), ?_⟩
  match hloop.toFirst with
  | .none (all := hall) =>
    intro j hj1 hj2 s hs hT
    obtain ⟨_, hsk⟩ := hall j hj1 hj2
    match hsk with
    | .empty (row := hnone) =>
      rw [hnone] at hs; simp at hs
    | .mismatch (sk := s') (row := hsome) (takes_run := htr) (remote_run := hfr) (no_hit := hno) =>
      rw [hsome, Result.ok.injEq, Option.some.injEq] at hs; subst s'
      obtain ⟨h1, h2, h3, h4⟩ := hT
      have hbt := UdpEffect.takes_of_run htr
      have hbr := UdpEffect.from_remote_of_run hfr
      rw [h3, Result.ok.injEq] at hbt; subst hbt
      rw [h4, Result.ok.injEq] at hbr; subst hbr
      simp [h1, h2] at hno
  | .hit (from_start := hfrom) (below := hbelow) (at_i := hat) .. =>
    obtain ⟨_, hh⟩ := hat
    match hh with
    | .found (sk := s) (row := hsome) (takes_run := htr) (remote_run := hfr) (hit := hhit) =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hhit
      obtain ⟨⟨⟨h1, h2⟩, rfl⟩, rfl⟩ := hhit
      exact
        { from_at := hfrom, below := hbelow,
          takes := ⟨s, hsome, ⟨h1, h2, UdpEffect.takes_of_run htr, UdpEffect.from_remote_of_run hfr⟩⟩ }

end UdpLayerRfc
