import IpRustReceive4
import IpRustStep

/-! # `portUnreachable4`: the transport has no listener for an IPv4 delivery

The engine's message names the delivery by its handle; the spec's message
names it by its datagram (`Message.portUnreachable4 p b`) and the transition
picks a position `i` of `delivered` whose delivery came from `p`
(`Transition.portUnreachable4`). Two outstanding deliveries can hold equal
datagrams (the same datagram received twice), and then the spec may forget
either. So the step theorem says which position the engine forgets, as
`release_refines` does, and states the refusal for that position.

* `PortVia4`: `Transition.portUnreachable4` through position `k`;
  `transition_port4` (every such transition is one of these) and
  `admitted_port4` (every admitted step is an accepted one through some `k`:
  the message is not a lower one).
* `datagram4_valid`, `port_valid4`: the checks of the transition, on the
  datagram itself: a well-formed, addressed `p` with `d.invoking = datagram4 p`
  exists exactly when `d.invoking` is well formed, addressed and as long as
  its Total Length (the checks the engine makes on the held datagram).
* `links_get_some`, `links_get_end`, `fits_after_spec`, `error_goes_config`,
  `error_action_keeps`: engine leaves.
* `port_unreachable4_refines`: both sides, for every handle and link. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpSpec

open FictionetSpec.Ip (byteAt be16 slice v4Ihl v4TotalLength)

/-- `Transition.portUnreachable4` through the delivery at position `k`. -/
def PortVia4 (cfg : Config) (s : Machine) (k : Nat) (p : List UInt8) (b : LinkCast)
    (after : Machine) : Prop :=
  ∃ d, (WellFormed4 p ∧ Addressed4 cfg p b) ∧
    (s.delivered[k]? = some d ∧ d.ipv6 = false ∧ d.invoking = datagram4 p) ∧
    IcmpDrain cfg ((s.forgetDelivery k).report d.reportable ⟨false, 3, 3, 0, d.invoking⟩) after

theorem transition_port4 {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast} :
    Transition cfg s (.portUnreachable4 p b) after ↔ ∃ k, PortVia4 cfg s k p b after := by
  constructor
  · intro h
    cases h with
    | portUnreachable4 =>
      rename_i d i context valid handled
      exact ⟨i, d, valid, context, handled⟩
  · rintro ⟨k, d, valid, context, handled⟩
    exact .portUnreachable4 s after p b d k valid context handled

/-- `portUnreachable4` is an upper message: every admitted step is an
accepted transition, through some position, to a state that fits. -/
theorem admitted_port4 {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (h : Admitted cfg s (.portUnreachable4 p b) after) :
    ∃ k, PortVia4 cfg s k p b after ∧ after.Fits cfg := by
  cases h with
  | accept t room =>
    obtain ⟨k, via⟩ := transition_port4.mp t
    exact ⟨k, via, room⟩
  | congested lower => exact lower.elim

theorem byteAt_take (p : List UInt8) {n i : Nat} (h : i < n) :
    byteAt (p.take n) i = byteAt p i := by
  simp [byteAt, h]

theorem total_bytes (p : List UInt8) : v4TotalLength p = byteAt p 2 * 256 + byteAt p 3 := by
  simp [v4TotalLength, be16, FictionetSpec.Ip.beNat, List.range_succ]

theorem ihl_take (p : List UInt8) {n : Nat} (h : 0 < n) : v4Ihl (p.take n) = v4Ihl p := by
  unfold v4Ihl; rw [byteAt_take _ h]

theorem total_take (p : List UInt8) {n : Nat} (h : 4 ≤ n) :
    v4TotalLength (p.take n) = v4TotalLength p := by
  rw [total_bytes, total_bytes, byteAt_take _ (by omega), byteAt_take _ (by omega)]

theorem slice_take (p : List UInt8) {n i l : Nat} (h : i + l ≤ n) :
    slice (p.take n) i l = slice p i l := by
  simp only [slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- The datagram of a well-formed packet is well formed, as long as its
Total Length, and addressed as the packet is. -/
theorem datagram4_valid (cfg : Config) (p : List UInt8) (b : LinkCast) (ok : WellFormed4 p) :
    WellFormed4 (datagram4 p) ∧ v4TotalLength (datagram4 p) = (datagram4 p).length ∧
      (Addressed4 cfg (datagram4 p) b ↔ Addressed4 cfg p b) := by
  obtain ⟨len20, ver, ihl5, ihlTotal, totalLen, sum⟩ := ok
  have t20 : 20 ≤ v4TotalLength p := by omega
  have dlen : (datagram4 p).length = v4TotalLength p := by
    simp [datagram4, List.length_take]; omega
  have ihl : v4Ihl (datagram4 p) = v4Ihl p := ihl_take p (by omega)
  have total : v4TotalLength (datagram4 p) = v4TotalLength p := total_take p (by omega)
  have hdr : header4 (datagram4 p) = header4 p := by
    rw [header4, ihl, header4, datagram4, List.take_take]
    congr 1
    omega
  have src : source4 (datagram4 p) = source4 p := slice_take p (by omega)
  have dst : destination4 (datagram4 p) = destination4 p := slice_take p (by omega)
  refine ⟨⟨by omega, ?_, by omega, by omega, by omega, by rw [hdr]; exact sum⟩, by omega, ?_⟩
  · rw [datagram4, byteAt_take _ (by omega)]; exact ver
  · simp only [Addressed4, src, dst]

/-- The transition's checks on the datagram `d.invoking`: some well-formed,
addressed packet has it as its datagram exactly when it is itself well
formed, as long as its Total Length, and addressed. -/
theorem port_valid4 (cfg : Config) (q : List UInt8) (b : LinkCast) :
    (∃ p, (WellFormed4 p ∧ Addressed4 cfg p b) ∧ q = datagram4 p) ↔
      WellFormed4 q ∧ v4TotalLength q = q.length ∧ Addressed4 cfg q b := by
  constructor
  · rintro ⟨p, ⟨ok, addressed⟩, rfl⟩
    obtain ⟨w, t, a⟩ := datagram4_valid cfg p b ok
    exact ⟨w, t, a.mpr addressed⟩
  · rintro ⟨ok, total, addressed⟩
    have e : datagram4 q = q := by simp [datagram4, total]
    exact ⟨q, ⟨ok, addressed⟩, e.symm⟩

end IpSpec

namespace IpRust

section Port

variable {B : Type} (bytes : B → List U8)

/-- A bind that returns normally ran its first computation to a value. -/
theorem ok_of_bind_ok {α β : Type} (x : Result α) (f : α → Result β) (y : β)
    (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem links_get_some {T : Type} {N : Usize} (l : types.Links T N) (row : Usize)
    (rq : row.val < N.val) (e : T) (h : l.items.val[row.val]? = some (some e)) :
    types.Links.get l row = ok (some e) := by
  unfold types.Links.get
  have notN : ¬ row ≥ N := fun g => by have := (UScalar.le_equiv _ _).mp g; omega
  obtain ⟨o, ho, hov⟩ := index_ok l.items row rq
  rw [h] at hov
  cases hov
  simp [notN, ho]

theorem links_get_end {T : Type} {N : Usize} (l : types.Links T N) (row : Usize)
    (big : row ≥ N) : types.Links.get l row = ok none := by
  unfold types.Links.get
  simp [big]

/-- `fits_after added freed` on a state within its budget, freeing at most
what it holds: the state less `freed`, plus `added`, is within the budget. -/
theorem fits_after_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (added freed : U64) (le : freed.val ≤ s.storage.val)
    (room : s.storage.val ≤ s.config.state_budget.val) :
    reassembly.Ip.fits_after inst s added freed =
      ok (decide (s.storage.val - freed.val + added.val ≤ s.config.state_budget.val)) := by
  unfold reassembly.Ip.fits_after
  have ge : s.storage ≥ freed := (UScalar.le_equiv _ _).mpr le
  simp only [ge, ↓reduceIte]
  obtain ⟨after, ha, hav⟩ := ok_of_spec (UScalar.sub_spec (x := s.storage) (y := freed) le)
  simp only [ha, bind_ok]
  have hav' : after.val = s.storage.val - freed.val := hav.1
  have under : ¬ after > s.config.state_budget := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [under, ↓reduceIte]
  obtain ⟨left, hl, hlv⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.config.state_budget) (y := after) (by omega))
  simp only [hl, bind_ok]
  congr 1
  have hlv' : left.val = s.config.state_budget.val - after.val := hlv.1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := (UScalar.le_equiv _ _).mp h
    omega
  · intro h
    exact (UScalar.le_equiv _ _).mpr (by omega)

/-- `error_goes` reads only the configuration of the engine. -/
theorem error_goes_config {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s' : engine.Ip B Q S F H) (h : s'.config = s.config) (r : engine.Report B) (credit : U64)
    (quote : engine.Quote) :
    engine.Ip.error_goes inst s' r credit quote = engine.Ip.error_goes inst s r credit quote := by
  unfold engine.Ip.error_goes engine.Ip.error_source
  rw [h]

/-- An IPv4 error that has a row in the ICMP queue and fits in 64 bits
leaves the delivery table, its chain, the serials and the next serial as
they were. -/
theorem error_action_keeps {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v4 : r.ipv6 = false) (hin : HeldIn bytes r.invoking)
    (long : 16 ≤ (held bytes r.invoking).length) (quote : engine.Quote)
    (room : s.icmp.len.val < Q.val)
    (budget : s.storage.val + (9 + (quoteFor4 (held bytes r.invoking) quote).length) < 2 ^ 64)
    (s' : engine.Ip B Q S F H) (run : engine.Ip.error_action inst s r quote = ok s') :
    s'.delivered = s.delivered ∧ s'.delivered_chain = s.delivered_chain ∧
      s'.serials = s.serials ∧ s'.next_serial = s.next_serial := by
  obtain ⟨o, ho, hc⟩ := error_source4_spec bytes inst s m rel r v4
  cases o with
  | none =>
    unfold engine.Ip.error_action at run
    simp [v4, ho] at run
    subst run
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some a =>
    obtain ⟨x, rfl, -⟩ := hc
    obtain ⟨xs, ring, -, -⟩ := rel.icmp
    have lenv : s.icmp.len.val = xs.length := ring.1
    obtain ⟨o', f, v, run', -⟩ :=
      error_action4_run bytes laws s r v4 hin long quote x ho xs ring (by omega) budget
    rw [run'] at run
    obtain rfl : _ = s' := by simpa using run
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A handle step to `s1`, then a step that leaves the delivery fields as
they were, is a handle step. -/
theorem HandlesStep.then_same {Q S F H : Usize} {s s1 s2 : engine.Ip B Q S F H}
    (h : HandlesStep s s1) (d : s2.delivered = s1.delivered)
    (c : s2.delivered_chain = s1.delivered_chain) (r : s2.serials = s1.serials)
    (n : s2.next_serial = s1.next_serial) : HandlesStep s s2 := by
  obtain ⟨⟨k1, k2, k3⟩, h2, ⟨h3, h4⟩⟩ := h
  have eN : ∀ h row, Names s2 h row ↔ Names s1 h row := by
    intro h row; unfold Names serialOf; rw [d, c, r]
  refine ⟨⟨by rw [n]; exact k1, fun h row lt nm => ?_, fun h row lt nm => ?_⟩,
    fun h row nm => ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := k2 h row lt ((eN h row).mp nm)
    exact ⟨a, by rw [d]; exact b⟩
  · rcases k3 h row lt nm with a | b
    · exact .inl ((eN h row).mpr a)
    · exact .inr fun row' x => b row' ((eN h row').mp x)
  · rcases h2 h row nm with a | b
    · exact .inl ((eN h row).mpr a)
    · exact .inr (by rw [d]; exact b)
  · rw [d, c]; exact h3
  · intro y hy hy'
    rw [d, c] at hy'
    rw [d]
    exact h4 y hy hy'

theorem names_same {Q S F H : Usize} {s1 s2 : engine.Ip B Q S F H}
    (d : s2.delivered = s1.delivered) (c : s2.delivered_chain = s1.delivered_chain)
    (r : s2.serials = s1.serials) (h : engine.Handle) (row : Nat) :
    Names s2 h row ↔ Names s1 h row := by
  unfold Names serialOf; rw [d, c, r]

theorem step_port_unreachable4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (handle : engine.Handle) (link : types.LinkCast) :
    engine.Ip.step inst s (.PortUnreachable4 handle link) =
      receive.Ip.port_unreachable4 inst s handle link := rfl

/-- `unreachable_ok4` is the transition's checks on the held delivery: an
IPv4 delivery whose datagram is well formed, as long as its Total Length,
and addressed for `link` (`IpSpec.port_valid4`). -/
theorem unreachable_ok4_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (e : engine.Delivery B) (din : DeliveryIn bytes e)
    (link : types.LinkCast) :
    ∃ v, receive.Ip.unreachable_ok4 inst s e link = ok v ∧
      (v = true ↔ isV6 e.source = false ∧ IpSpec.WellFormed4 (held bytes e.invoking) ∧
        FictionetSpec.Ip.v4TotalLength (held bytes e.invoking) = (held bytes e.invoking).length ∧
        IpSpec.Addressed4 (conf s.config Q S F H) (held bytes e.invoking) (linkCast link)) := by
  unfold receive.Ip.unreachable_ok4
  rw [is_v6_spec, bind_ok]
  cases hv : isV6 e.source with
  | true => exact ⟨false, by simp, by simp⟩
  | false =>
    obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws e.invoking din.2.2
    simp only [Bool.false_eq_true, ↓reduceIte, hsl, bind_ok]
    obtain ⟨o, ho, hov⟩ := ok_of_spec (well_formed4_step sl)
    rw [hslv] at hov
    rw [ho, bind_ok]
    cases o with
    | none => exact ⟨false, by simp, by simp only [Bool.false_eq_true, false_iff]; tauto⟩
    | some l =>
      obtain ⟨ihl, total⟩ := l
      obtain ⟨wf, -, htotal⟩ := hov
      have sllen : (Slice.len sl).val = (held bytes e.invoking).length := by
        rw [← hslv, octets_length]; simp
      by_cases eq : total.val = (held bytes e.invoking).length
      · have tv : total.val = (Slice.len sl).val := eq.trans sllen.symm
        have long : 20 ≤ sl.val.length := by
          have := wf.1; rw [← hslv, octets_length] at this; exact this
        obtain ⟨src, dst, hsrc, hdst, es, ed⟩ := addresses4 sl long
        rw [hslv] at es ed
        obtain ⟨a, ha, hav⟩ := addressed4_spec inst s _ src dst link es ed
        refine ⟨a, by simp [bne_iff_ne, u_eq, tv, hsrc, hdst, ha], ?_⟩
        rw [hav]
        constructor
        · intro h; exact ⟨by simp, wf, by omega, h⟩
        · intro h; exact h.2.2.2
      · have tv : total.val ≠ sl.val.length := by rw [← octets_length, hslv]; omega
        refine ⟨false, by simp [bne_iff_ne, u_eq, tv], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨-, -, t, -⟩
        omega


/-- `portUnreachable4`, for every handle and link. When the handle names an
outstanding delivery (the handle's row, at position `k` of the delivery
chain, holding `e`), the engine takes the message exactly when the spec has
a fitting `Transition.portUnreachable4` through position `k`: it forgets
`e` and, when `e` is reportable and a source exists, queues Port
Unreachable (longest quote when it fits, else the shortest), and the state
is related to that admitted successor; afterwards the handle names nothing.
It refuses, unchanged, when the handle names nothing, or when no packet and
no successor through position `k` fits (the delivery is not an IPv4
datagram well formed and addressed for `link`, or the report finds no
room). Every admitted step of a `portUnreachable4` is accepted through some
position (`IpSpec.admitted_port4`). -/
theorem port_unreachable4_refines {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (handle : engine.Handle) (link : types.LinkCast) :
    ∃ r s', engine.Ip.step inst s (.PortUnreachable4 handle link) = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        ∃ k row e t, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
          Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
          m.delivered[k]? = some (delivery bytes e) ∧
          IpSpec.PortVia4 (conf s.config Q S F H) m k (delivery bytes e).invoking
            (linkCast link) t ∧
          IpSpec.Admitted (conf s.config Q S F H) m
            (.portUnreachable4 (delivery bytes e).invoking (linkCast link)) t ∧
          Rel bytes s' t ∧ ∀ row', ¬ Names s' handle row'
      else s' = s ∧
        ((∀ row, ¬ Names s handle row) ∨
          ∃ k row e, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
            Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
            m.delivered[k]? = some (delivery bytes e) ∧
            ¬ ∃ p t, IpSpec.PortVia4 (conf s.config Q S F H) m k p (linkCast link) t ∧
              t.Fits (conf s.config Q S F H)) := by
  rw [step_port_unreachable4]
  obtain ⟨row, hrow, out⟩ := delivered_at_spec bytes inst s m rel handle
  by_cases big : row ≥ Q
  · have nq : ¬ row.val < Q.val := fun h => by have := (UScalar.le_equiv _ _).mp big; omega
    rw [ite_no nq] at out
    refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold receive.Ip.port_unreachable4 receive.Ip.row_unreachable_ok4
      simp [hrow, links_get_end _ _ big]
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]; exact .inl out
  have rq : row.val < Q.val := by
    have : ¬ Q.val ≤ row.val := fun h => big ((UScalar.le_equiv _ _).mpr h)
    omega
  rw [ite_yes rq] at out
  have names := out
  -- Releasing the same handle forgets the same row: its theorem gives the
  -- position, the delivery and the related state after the forget.
  obtain ⟨r1, s1, hrel, cfg1, hs1, rcases⟩ := release_refines bytes s m rel handle (inst := inst)
  cases r1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rcases
    exact absurd names (rcases.2 _)
  | true =>
  simp only [↓reduceIte] at rcases
  obtain ⟨k, row', e, hk, names', item, mk, -, rel1, gone⟩ := rcases
  have rr : row' = row.val := names'.2.1.trans names.2.1.symm
  subst rr
  have forget : engine.Ip.forget inst s row = ok s1 := by
    unfold engine.Ip.release at hrel
    rw [hrow, bind_ok] at hrel
    simp only [big, ↓reduceIte] at hrel
    obtain ⟨x, hx, hok⟩ := ok_of_bind_ok _ _ _ hrel
    obtain rfl : x = s1 := by simpa using hok
    exact hx
  -- The delivery, its ranges and its charge.
  obtain ⟨okL, xs, holds, hm, hin⟩ := rel.delivered
  have hkm : k < m.delivered.length := (List.getElem?_eq_some_iff.mp mk).1
  have hk' : k < xs.length := by rw [hm, List.length_map] at hkm; exact hkm
  obtain ⟨row2, hr2, item2⟩ := holds.items k hk'
  rw [hk] at hr2
  cases hr2
  rw [item] at item2
  have exk : e = xs[k] := by simpa using item2
  have din : DeliveryIn bytes e := hin e (by rw [exk]; exact List.getElem_mem hk')
  have get : types.Links.get s.delivered row = ok (some e) := links_get_some _ row rq e item
  let cfg := conf s.config Q S F H
  let q := held bytes e.invoking
  have dinv : (delivery bytes e).invoking = q := rfl
  -- What the spec's transition needs of position `k`, for any packet.
  have viaOf : ∀ p t, IpSpec.PortVia4 cfg m k p (linkCast link) t →
      isV6 e.source = false ∧ IpSpec.WellFormed4 q ∧
        FictionetSpec.Ip.v4TotalLength q = q.length ∧ IpSpec.Addressed4 cfg q (linkCast link) ∧
        IpSpec.IcmpDrain cfg ((m.forgetDelivery k).report e.reportable ⟨false, 3, 3, 0, q⟩) t := by
    rintro p t ⟨d, valid, ⟨hd, v4, inv⟩, drain⟩
    rw [mk] at hd
    cases hd
    obtain ⟨w, tl, a⟩ := (IpSpec.port_valid4 cfg q (linkCast link)).mp ⟨p, valid, inv⟩
    exact ⟨v4, w, tl, a, drain⟩
  obtain ⟨v, hv, hvv⟩ := unreachable_ok4_spec bytes laws s e din link
  have okRun : receive.Ip.row_unreachable_ok4 inst s row link = ok v := by
    unfold receive.Ip.row_unreachable_ok4; rw [get, bind_ok]; exact hv
  cases hvb : v with
  | false =>
    rw [hvb] at okRun
    refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold receive.Ip.port_unreachable4; rw [hrow, bind_ok, okRun]; simp
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      refine .inr ⟨k, row.val, e, hk, names, item, mk, ?_⟩
      rintro ⟨p, t, via, -⟩
      obtain ⟨a, b, c, d, -⟩ := viaOf p t via
      have := hvv.mpr ⟨a, b, c, d⟩
      rw [hvb] at this
      cases this
  | true =>
  rw [hvb] at okRun
  obtain ⟨v4e, wf, total, addressed⟩ := hvv.mp hvb
  replace wf : IpSpec.WellFormed4 q := wf
  replace total : FictionetSpec.Ip.v4TotalLength q = q.length := total
  have dq : IpSpec.datagram4 q = q := by
    rw [IpSpec.datagram4, total]; exact List.take_of_length_le (le_refl _)
  have valid : IpSpec.WellFormed4 q ∧ IpSpec.Addressed4 cfg q (linkCast link) := ⟨wf, addressed⟩
  have viaStep : ∀ t, IpSpec.IcmpDrain cfg
      ((m.forgetDelivery k).report e.reportable ⟨false, 3, 3, 0, q⟩) t →
      IpSpec.PortVia4 cfg m k q (linkCast link) t := fun t drain =>
    ⟨delivery bytes e, valid, ⟨mk, v4e, by rw [dinv, dq]⟩, drain⟩
  -- From here on, the engine takes the message exactly when a drain of the
  -- report on the forgotten state fits.
  suffices key : (∃ s', receive.Ip.port_unreachable4 inst s handle link = ok (true, s') ∧
        s'.config = s.config ∧ HandlesStep s s' ∧ (∀ row', ¬ Names s' handle row') ∧
        ∃ t, IpSpec.IcmpDrain cfg
          ((m.forgetDelivery k).report e.reportable ⟨false, 3, 3, 0, q⟩) t ∧
          t.Fits cfg ∧ Rel bytes s' t) ∨
      (receive.Ip.port_unreachable4 inst s handle link = ok (false, s) ∧
        ¬ ∃ t, IpSpec.IcmpDrain cfg
          ((m.forgetDelivery k).report e.reportable ⟨false, 3, 3, 0, q⟩) t ∧ t.Fits cfg) by
    rcases key with ⟨s', run, c, hs, g, t, drain, fits, rel'⟩ | ⟨run, none⟩
    · refine ⟨true, s', run, c, hs, ?_⟩
      simp only [↓reduceIte]
      have via := viaStep t drain
      exact ⟨k, row.val, e, t, hk, names, item, mk, via,
        .accept (IpSpec.transition_port4.mpr ⟨k, via⟩) fits, rel', g⟩
    · refine ⟨false, s, run, rfl, HandlesStep.refl s, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      refine .inr ⟨k, row.val, e, hk, names, item, mk, ?_⟩
      rintro ⟨p, t, via, fits⟩
      exact none ⟨t, (viaOf p t via).2.2.2.2, fits⟩
  have long : 16 ≤ q.length := by have := wf.1; omega
  obtain ⟨h, hh, hhv, hhin⟩ := held_clone bytes laws e.invoking
  have hinR : HeldIn bytes h := hhin din.2.2
  let r : engine.Report B :=
    { ipv6 := false, kind := 3#u8, code := 3#u8, pointer := 0#u32, invoking := h }
  have rv : reportView bytes r = ⟨false, 3, 3, 0, q⟩ := by simp [reportView, r, hhv, q]
  have longR : 16 ≤ (held bytes r.invoking).length := by simp only [r, hhv]; exact long
  have head : receive.Ip.port_unreachable4 inst s handle link =
      receive.Ip.port_unreachable inst s row false := by
    unfold receive.Ip.port_unreachable4; rw [hrow, bind_ok, okRun]; simp
  have ctx : receive.Ip.context_at inst s row = ok (some (e.reportable, h)) := by
    unfold receive.Ip.context_at receive.context_of; rw [get, bind_ok]; simp [hh]
  have fits1 : (m.forgetDelivery k).Fits cfg := by have := rel1.fits; rwa [cfg1] at this
  cases hrep : e.reportable with
  | false =>
    -- Not reportable: the delivery is forgotten and nothing is queued.
    refine .inl ⟨s1, ?_, cfg1, hs1, gone, m.forgetDelivery k, ?_, fits1, rel1⟩
    · rw [head]; unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]; simp [hrep, forget]
    · simp only [IpSpec.Machine.report, Bool.false_eq_true, ↓reduceIte]
      exact .done _ rel1.controls rel1.errors
  | true =>
  have mid : (m.forgetDelivery k).report true ⟨false, 3, 3, 0, q⟩ =
      { m.forgetDelivery k with errors := [reportView bytes r] } := by
    rw [rv]; simp [IpSpec.Machine.report, rel1.errors]
  have rv4 : (reportView bytes r).ipv6 = false := by rw [rv]
  have icmpK : (m.forgetDelivery k).icmpTransmitted = m.icmpTransmitted := rfl
  obtain ⟨xsI, ring, hmI, -⟩ := rel.icmp
  have lenv : s.icmp.len.val = xsI.length := ring.1
  have room1 : xsI.length < Q.val → s1.icmp.len.val < Q.val := by
    intro lt
    obtain ⟨x1, ring1, hm1, -⟩ := rel1.icmp
    have l1 : x1.length = xsI.length := by
      have := congrArg List.length hm1
      rw [icmpK, hmI] at this
      simpa using this.symm
    have := ring1.1
    omega
  -- A report that is sent leaves the delivery fields as `forget` left them.
  have sentRun : ∀ (quote : engine.Quote) (eff : IpSpec.IcmpEffect) (a : List UInt8),
      IpSpec.ErrorSource cfg (reportView bytes r) a →
      eff.apply (m.forgetDelivery k) =
        IpSpec.sent4 (m.forgetDelivery k) (reportView bytes r) a
          (quoteFor4 (held bytes r.invoking) quote) →
      (eff.apply (m.forgetDelivery k)).Fits cfg →
      ((eff.apply (m.forgetDelivery k)).Fits cfg →
        ∃ s', engine.Ip.error_action inst s1 r quote = ok s' ∧ s'.config = s.config ∧
          HandlesStep s1 s' ∧ Rel bytes s' (eff.apply (m.forgetDelivery k))) →
      ∃ s2, engine.Ip.error_action inst s1 r quote = ok s2 ∧ s2.config = s.config ∧
        HandlesStep s s2 ∧ (∀ row', ¬ Names s2 handle row') ∧
        Rel bytes s2 (eff.apply (m.forgetDelivery k)) := by
    intro quote eff a valid apply fit fitX
    obtain ⟨s2, run2, c2, -, rel2⟩ := fitX fit
    have rows : xsI.length < Q.val := by
      have := fit.2.2.2.1
      rw [apply] at this
      simp only [IpSpec.sent4, List.length_append, List.length_singleton, icmpK, hmI,
        List.length_map, cfg, conf] at this
      omega
    have a4len : a.length = 4 := by
      unfold IpSpec.ErrorSource at valid; simp [rv4] at valid; exact valid.1
    have src4 : (IpSpec.source4 (reportView bytes r).invoking).length = 4 := by
      rw [rv]; simp [IpSpec.source4, FictionetSpec.Ip.slice]; omega
    have budget1 : s1.storage.val + (9 + (quoteFor4 (held bytes r.invoking) quote).length)
        < 2 ^ 64 := by
      have st := fit.1
      rw [apply, IpSpec.sent4_storage, a4len, src4] at st
      have b := s.config.state_budget.hBounds
      have := rel1.storage
      simp only [cfg, conf] at st
      simp at b
      omega
    obtain ⟨kd, kc, ks, kn⟩ :=
      error_action_keeps bytes laws s1 (m.forgetDelivery k) rel1 r rfl hinR longR quote
        (room1 rows) budget1 s2 run2
    exact ⟨s2, run2, c2, HandlesStep.then_same hs1 kd kc ks kn,
      fun row' n => gone row' ((names_same kd kc ks handle row').mp n), rel2⟩
  obtain ⟨effL, goesL, actL, hgoesL, iffL, storL, emptyL, sendL, fitL⟩ :=
    error_action_spec bytes laws s1 (m.forgetDelivery k) rel1 r rfl hinR longR .Longest
      s.error_credit
  rw [cfg1] at actL sendL fitL
  rw [error_goes_config inst s s1 cfg1] at hgoesL
  simp only [r] at hgoesL
  have pre : ∀ X, receive.Ip.port_unreachable inst s row false = X →
      receive.Ip.port_unreachable4 inst s handle link = X := fun X h0 => by rw [head]; exact h0
  cases goesL with
  | none =>
    have e0 : effL = {} := iffL.mp rfl
    subst e0
    refine .inl ⟨s1, pre _ (by
      unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]; simp [hrep, hgoesL, forget]),
      cfg1, hs1, gone, m.forgetDelivery k, ?_,
      fits1, rel1⟩
    rw [mid]
    have d := drain_one rel1.controls rel1.errors actL
    rwa [empty_apply] at d
  | some L =>
    have ne : effL ≠ {} := fun h0 => by have := iffL.mpr h0; simp at this
    obtain ⟨a, validA, applyL⟩ := sendL ne
    have storL' := storL L rfl
    rw [applyL] at storL'
    -- Any fitting drain queues one more ICMP message, which needs a row.
    have rows : ∀ t, IpSpec.IcmpDrain cfg ((m.forgetDelivery k).report true ⟨false, 3, 3, 0, q⟩) t →
        t.Fits cfg → xsI.length < Q.val := by
      intro t d f
      rw [mid] at d
      rcases IpSpec.drain_report4 _ _ t _ rv4 rel1.controls rel1.errors d with
        ⟨_, none⟩ | ⟨src, qq, -, -, -, rfl⟩
      · exact absurd validA (none a)
      · have := f.2.2.2.1
        simp only [IpSpec.sent4, List.length_append, List.length_singleton, icmpK, hmI,
          List.length_map, cfg, conf] at this
        omega
    by_cases full : Q.val ≤ s.icmp.len.val
    · refine .inr ⟨pre _ (by
        unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]
        simp [hrep, hgoesL, fictionet_core.deque.Deque.impl.len, full]),
      fun ⟨t, d, f⟩ => ?_⟩
      have := rows t d f
      omega
    have roomv : xsI.length < Q.val := by omega
    have row1 : (m.forgetDelivery k).icmpTransmitted.length + 1 ≤ cfg.outgoingRows := by
      simp only [icmpK, hmI, List.length_map, cfg, conf]; omega
    -- The charge the forget frees.
    have mkv : m.delivered[k] = delivery bytes e := by
      have g := mk
      rw [List.getElem?_eq_getElem hkm] at g
      exact Option.some.inj g
    have split := storage_forget m k hkm
    rw [mkv] at split
    have st := rel.storage
    have st1 := rel1.storage
    have bound := s.storage.hBounds
    obtain ⟨c, hc, hcv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst e din
      (by simp at bound; omega)
    obtain ⟨freed, hfr, hfrv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
    have charge : engine.Ip.delivered_charge inst s row = ok freed := by
      unfold engine.Ip.delivered_charge engine.delivered_storage
      simp [get, hc, hfr]
    have le : freed.val ≤ s.storage.val := by rw [hfrv, hcv]; simp; omega
    have fa := fits_after_spec inst s L freed le rel.room
    have fa' : (s.storage.val - freed.val + L.val ≤ s.config.state_budget.val) ↔
        (m.forgetDelivery k).storage + L.val ≤ cfg.stateBudget := by
      simp only [cfg, conf]; rw [hfrv, hcv]; simp; omega
    by_cases fitsL : (m.forgetDelivery k).storage + L.val ≤ cfg.stateBudget
    · have fit : (effL.apply (m.forgetDelivery k)).Fits cfg := by
        rw [applyL]; refine sent4_fits fits1 ?_ row1; rw [storL']; exact fitsL
      obtain ⟨s2, run2, c2, hs2, g2, rel2⟩ := sentRun .Longest effL a validA applyL fit fitL
      refine .inl ⟨s2, pre _ ?_, c2, hs2, g2, effL.apply (m.forgetDelivery k), ?_, fit, rel2⟩
      · unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]
        simp only [r] at run2
        simp [hrep, hgoesL, fictionet_core.deque.Deque.impl.len, full, charge, fa,
          fa'.mpr fitsL, forget, run2]
      · rw [mid]; exact drain_one rel1.controls rel1.errors actL
    obtain ⟨effS, goesS, actS, hgoesS, iffS, storS, emptyS, sendS, fitS⟩ :=
      error_action_spec bytes laws s1 (m.forgetDelivery k) rel1 r rfl hinR longR .Shortest
        s.error_credit
    rw [cfg1] at actS sendS fitS emptyS
    rw [error_goes_config inst s s1 cfg1] at hgoesS
    simp only [r] at hgoesS
    cases goesS with
    | none => exact absurd validA ((emptyS (iffS.mp rfl)).2 _)
    | some T =>
      have neS : effS ≠ {} := fun h0 => by have := iffS.mpr h0; simp at this
      obtain ⟨a', validS, applyS⟩ := sendS neS
      have storS' := storS T rfl
      rw [applyS] at storS'
      have faS := fits_after_spec inst s T freed le rel.room
      have faS' : (s.storage.val - freed.val + T.val ≤ s.config.state_budget.val) ↔
          (m.forgetDelivery k).storage + T.val ≤ cfg.stateBudget := by
        simp only [cfg, conf]; rw [hfrv, hcv]; simp; omega
      by_cases fitsT : (m.forgetDelivery k).storage + T.val ≤ cfg.stateBudget
      · have fit : (effS.apply (m.forgetDelivery k)).Fits cfg := by
          rw [applyS]; refine sent4_fits fits1 ?_ row1; rw [storS']; exact fitsT
        obtain ⟨s2, run2, c2, hs2, g2, rel2⟩ := sentRun .Shortest effS a' validS applyS fit fitS
        refine .inl ⟨s2, pre _ ?_, c2, hs2, g2, effS.apply (m.forgetDelivery k), ?_, fit, rel2⟩
        · unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]
          simp only [r] at run2
          simp [hrep, hgoesL, fictionet_core.deque.Deque.impl.len, full, charge, fa,
            fa'.not.mpr fitsL, hgoesS, faS,
            faS'.mpr fitsT, forget, run2]
        · rw [mid]; exact drain_one rel1.controls rel1.errors actS
      · refine .inr ⟨pre _ ?_, fun anyFit => ?_⟩
        · unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]
          simp [hrep, hgoesL, fictionet_core.deque.Deque.impl.len, full, charge, fa,
            fa'.not.mpr fitsL, hgoesS, faS, faS'.not.mpr fitsT]
        · -- The least drain fits (`report4_least`), and it is the short one.
          obtain ⟨t, d, f⟩ := anyFit
          rw [mid] at d
          have least := IpSpec.report4_least _ (m.forgetDelivery k) _ rv4 rel1.controls
            rel1.errors a' validS
            ⟨t, d, f⟩
          have st := least.1
          have e' : IpSpec.shortQuote4 (reportView bytes r).invoking =
              quoteFor4 (held bytes r.invoking) .Shortest := by simp [quoteFor4, reportView]
          rw [e', storS'] at st
          exact fitsT st

end Port

end IpRust

#print axioms IpSpec.transition_port4
#print axioms IpSpec.admitted_port4
#print axioms IpSpec.datagram4_valid
#print axioms IpSpec.port_valid4
#print axioms IpRust.fits_after_spec
#print axioms IpRust.error_goes_config
#print axioms IpRust.error_action_keeps
#print axioms IpRust.HandlesStep.then_same
#print axioms IpRust.unreachable_ok4_spec
#print axioms IpRust.port_unreachable4_refines
