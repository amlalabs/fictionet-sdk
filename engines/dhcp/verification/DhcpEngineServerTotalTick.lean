import DhcpEngineServerTick
import DhcpEngineServerDraft
import DhcpEngineServerPlacesUnmark

/-! # `tick` never panics

`tick_total_of_places`: from every state the invariant holds in, whose
places arena is lawful and well formed (`PlacesOk`), `Server::tick` returns,
whatever the milliseconds passed. The clock's unmarks return on such an
arena (`DhcpEngineServerPlacesUnmark`). Its one subtraction that could fail
is `table::probation_over`'s `now_s - d.at_s`, computed before its test
`d.at_s <= now_s` (a non-short-circuit `&`), in `unmark_probation_over` and
in `drop_declined`: it returns because the invariant records that no
declined row is marked after the clock (`Inv.declTimes`), and the clock only
moves forward. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerDrop
open DhcpServerSound (bind_ok_inv)
open DhcpServerPlacesUnmark (probation_over_total PlacesOk PlacesLawful)

namespace DhcpServerTotalTick

theorem drop_declined_loop_total (orig : List server.Declined) (len : Usize) (now : U64)
    (probation : Option U64) (hlen : len.val ≤ orig.length)
    (hat : ∀ d ∈ orig.take len.val, d.at_s.val ≤ now.val) :
    ∀ (n : Nat) (rows : Slice server.Declined) (kept i : Usize), len.val - i.val = n →
      i.val ≤ len.val → Compacted (declinedKept now probation) orig rows.val kept.val i.val →
      ∃ r, server.table.drop_declined_loop rows len now probation kept i = ok r := by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hi hc
    rw [server.table.drop_declined_loop]
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro rows kept i hn hi hc
    have hlt : i < len := (UScalar.lt_equiv _ _).2 (by omega)
    have hio : i.val < orig.length := by omega
    have hir : i.val < rows.val.length := by rw [hc.len]; exact hio
    have hget := hc.get hio
    have hidx : Slice.index_usize rows i = ok orig[i.val] := by
      rw [← hget]; simp [Slice.index_usize, List.getElem?_eq_getElem hir]
    have hmax : rows.val.length ≤ Usize.max := rows.property
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    have hd : orig[i.val].at_s.val ≤ now.val :=
      hat _ (List.mem_iff_getElem.2 ⟨i.val, by simp; omega, by simp⟩)
    obtain ⟨b, hb⟩ := probation_over_total orig[i.val] now probation hd
    have hbv := probation_over_ok _ _ _ _ hb
    rw [server.table.drop_declined_loop]
    simp only [hlt, ↓reduceIte, hidx, bind_ok, hb]
    cases b with
    | true =>
      simp only [↓reduceIte, hi1, bind_ok]
      have hskip := hc.skip hio (by simp [declinedKept, ← hbv])
      exact ih rows kept i1 (by omega) (by omega) (by rw [hi1v, h1]; exact hskip)
    | false =>
      have hk : kept.val < rows.val.length := by have := hc.le; omega
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows kept orig[i.val] hk)
      obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := kept) (y := 1#usize) (by have := hc.le; scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hs, hk1, hi1, bind_ok]
      have hkeep := hc.keep hio (by simp [declinedKept, ← hbv])
      rw [← Slice.set_val_eq, ← hsv] at hkeep
      exact ih s k1 i1 (by omega) (by omega) (by rw [hk1v, hi1v, h1]; exact hkeep)

/-- `drop_declined` returns when no row in use is marked after `now`. -/
theorem drop_declined_total (rows : Slice server.Declined) (len : Usize) (now : U64)
    (probation : Option U64) (hlen : len.val ≤ rows.val.length)
    (hat : ∀ d ∈ rows.val.take len.val, d.at_s.val ≤ now.val) :
    ∃ r, server.table.drop_declined rows len now probation = ok r :=
  drop_declined_loop_total rows.val len now probation hlen hat len.val rows 0#usize 0#usize
    (by simp) (by simp) (Compacted.start _ _)

/-- `tick` returns from every invariant state. Not proved: false as typed since the
regenerated `tick` marks places (`Server::unmark_*` into `places::mark`), and `Inv` and `Laws`
say nothing of the places arena; a state that keeps every field `Inv` reads but whose places
arena is empty panics in `places::bump`. `tick_total_of_places` is the statement that holds. -/
theorem tick_total {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (laws : Laws inst)
    (config : server.config.Config) (s : server.Server M B O D Pl J) (hinv : Inv inst config s)
    (ms : U64) : ∃ r, server.Server.tick inst s ms = ok r := by
  -- NO RULING NEEDED (calls.md, 2026-12-03): config agreement / invariant work, not a native-vs-spec call.
  sorry

/-- `tick` returns from every invariant state whose places arena is lawful and well formed. -/
theorem tick_total_of_places {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (laws : Laws inst) (hpl : PlacesLawful inst) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (hinv : Inv inst config s) (hok : PlacesOk inst s)
    (ms : U64) : ∃ r, server.Server.tick inst s ms = ok r := by
  unfold server.Server.tick
  rw [DhcpEngineClient.limit_eq, bind_ok]
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (U64.sub_spec (x := 4611686018427387904#u64) (y := s.now_ms) (by have := hinv.now; omega))
  rw [hi1, bind_ok]
  split_ifs with hgt
  · exact ⟨_, rfl⟩
  · have hms : ms.val ≤ i1.val := DhcpServerSound.val_le_of_not_lt hgt
    obtain ⟨bs, hbs, -⟩ := Library.ok_of_spec (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (U64.add_spec (x := s.now_ms) (y := ms) (by scalar_tac))
    obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec z (y := 1000#u64) (by simp))
    obtain ⟨p1, he, hok1⟩ := DhcpServerPlacesUnmark.unmark_expired_ok inst hpl laws.bindings
      { s with now_ms := z } bs y hinv.blen (hok.congr rfl rfl rfl)
    obtain ⟨p2, hu, hok2⟩ := DhcpServerPlacesUnmark.unmark_ended_offers_ok inst hpl laws.offers
      { s with now_ms := z, arenas := { s.arenas with places := p1 } } z hinv.olen hok1
    obtain ⟨offs, back, hor, hom, -⟩ := laws.offers s.arenas.offers
    have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers =
        offs.val := by simp [viewOf, hor]
    obtain ⟨k2, offs', hdo, -⟩ := drop_offers_spec offs s.offers_len z
      (by rw [← hvo]; exact hinv.olen)
    have hyz : y.val = z.val / 1000 := by simpa using hyv
    have hat : ∀ d ∈ (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
        s.arenas.declined).take s.declined_len.val, d.at_s.val ≤ y.val := by
      intro d hd
      have hd' : d ∈ declinedOf inst s := by simpa [declinedOf] using hd
      have := hinv.declTimes d hd'
      simp only [nowOf] at this
      rw [hyz]
      exact this.trans (Nat.div_le_div_right (by omega))
    obtain ⟨p3, hpo, -⟩ := DhcpServerPlacesUnmark.unmark_probation_over_ok inst hpl laws.declined
      { s with now_ms := z, offers_len := k2, arenas := { s.arenas with places := p2, offers := back offs' } }
      y s.config.decline_probation_s hinv.dlen (hok2.congr rfl rfl rfl) hat
    obtain ⟨decl, back1, hdr, hdm, -⟩ := laws.declined s.arenas.declined
    have hvd : viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined =
        decl.val := by simp [viewOf, hdr]
    obtain ⟨⟨k4, decl'⟩, hdd⟩ := drop_declined_total decl s.declined_len y
      s.config.decline_probation_s (by rw [← hvd]; exact hinv.dlen) (by rw [← hvd]; exact hat)
    simp only [hbs, hz, hy, bind_ok, he, hu]
    simp only [hom, DhcpServerDraft.bind_ok₂, hdo]
    simp only [hpo, bind_ok]
    simp only [hdm, DhcpServerDraft.bind_ok₂, hdd]
    exact ⟨_, rfl⟩

end DhcpServerTotalTick
