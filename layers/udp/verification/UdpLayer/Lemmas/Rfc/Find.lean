import UdpLayer.Lemmas.Rfc.Octets

/-! # Finding the socket

`Takes` is the receive port of a socket taking an arrival (RFC 1122 3.2.1.3,
4.1.3.5; RFC 8085 5); `takes_spec`, `from_remote_spec` and `find_loop_spec`
state `takes`, `from_remote` and `Udp::find`'s loop through it. -/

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
  unfold from_remote
  rcases r with _ | ⟨a, pt⟩
  · exact ⟨true, rfl, by simp⟩
  · obtain ⟨b, hb, hbv⟩ := bound_to_spec (some a) src
    refine ⟨decide (pt = sport) && sport != 0#u16 && b, by simp [hb], ?_⟩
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
  unfold takes
  rcases a with _ | x
  · exact ⟨true, rfl, by simp⟩
  · rcases o with _ | d
    · exact ⟨false, rfl, by simp [localOcts]⟩
    · obtain ⟨b, hb, hbv⟩ := bound_to_spec (some x) d
      exact ⟨b, hb, by rw [hbv]; simp⟩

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

theorem find_loop_spec
    (t : R) (port : U16) (dest : Option fictionet_core.addresses.Address)
    (src : fictionet_core.addresses.Address) (sport : U16) (count : Usize)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      ∃ r, Udp.find_loop mem t port dest src sport count at' = ok r ∧
        match r with
        | some j => Found mem t port dest src sport count at' j
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) → ¬ Takes s port dest src sport := by
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.find_loop]
      have : ¬ at' < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro j hj hj' s _ _
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < count := by scalar_tac
    obtain ⟨o, ho⟩ := hrow at'
    obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
      have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, hr, hm⟩ := ih at1 (by omega)
    have tail : ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at' = ok (some s) → ¬ Takes s port dest src sport →
        ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s',
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s') → (∀ j : Usize, at1.val ≤ j.val → j.val < count.val → ∀ s,
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) → ¬ Takes s port dest src sport) →
            ¬ Takes s' port dest src sport := by
      intro s hs hn j hj hj' s' hs' hall
      by_cases e : j.val = at'.val
      · have : j = at' := UScalar.eq_of_val_eq e
        subst this
        rw [hs] at hs'
        simp only [Result.ok.injEq, Option.some.injEq] at hs'
        subst hs'
        exact hn
      · exact hall j (by omega) hj' s' hs'
    rcases o with _ | s
    · refine ⟨r, ?_, ?_⟩
      · rw [Udp.find_loop]
        simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hr]
      · rcases r with _ | j
        · intro j hj hj' s' hs'
          by_cases e : j.val = at'.val
          · have : j = at' := UScalar.eq_of_val_eq e
            subst this
            rw [ho] at hs'
            simp at hs'
          · exact hm j (by omega) hj' s' hs'
        · exact { from_at := by have := hm.from_at; omega, below := hm.below, takes := hm.takes }
    · obtain ⟨b, hb, -⟩ := takes_spec s.address dest
      obtain ⟨b1, hb1, -⟩ := from_remote_spec s.remote src sport
      by_cases hT : Takes s port dest src sport
      · refine ⟨some at', ?_, { from_at := le_refl _, below := hlt, takes := ⟨s, ho, hT⟩ }⟩
        rw [Udp.find_loop]
        obtain ⟨h1, h2, h3, h4⟩ := hT
        simp [hlt, ho, h1, h2, h3, h4]
      · have hcond : ¬ ((((s.port = port) && (port != 0#u16)) && b) && b1) = true := by
          intro hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
          exact hT ⟨h1, h2, h3 ▸ hb, h4 ▸ hb1⟩
        refine ⟨r, ?_, ?_⟩
        · rw [Udp.find_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hb, hb1, hcond, hat1, hr]
          simp
        · rcases r with _ | j
          · intro j hj hj' s' hs'
            exact tail s ho hT j hj hj' s' hs' hm
          · exact { from_at := by have := hm.from_at; omega, below := hm.below, takes := hm.takes }

end UdpLayerRfc
