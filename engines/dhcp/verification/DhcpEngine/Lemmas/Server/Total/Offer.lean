import DhcpEngine.Effect.Server.Drop
import DhcpEngine.Effect.Server.Sound
import DhcpEngine.Effect.Server.Table.SameKey
import DhcpEngine.Lemmas.Server.TableR
import DhcpEngine.Lemmas.Server.TableD
import DhcpEngine.Lemmas.Server.OutLen

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerTotalGrant

namespace DhcpServerTotalRequest

variable {M B O D J : Type} (inst : server.Memory M B O D J)

theorem drop_key_offers_loop_total (rows0 : List server.Offer) (len : Usize) (key : server.Key)
    (hk : key.length.val ≤ 255) (hlen : len.val ≤ rows0.length)
    (hrows : ∀ o ∈ rows0.take len.val, o.key.length.val ≤ 255) :
    ∀ (n : Nat) (rows : Slice server.Offer) (kept i : Usize), len.val - i.val = n →
      i.val ≤ len.val →
      DhcpServerDrop.Compacted (DhcpServerTableR.keepOffer key) rows0 rows.val kept.val i.val →
      ∃ r, server.table.drop_key_offers_loop rows len key kept i = ok r := by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hi hc
    rw [server.table.drop_key_offers_loop]
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro rows kept i hn hi hc
    have hlt : i < len := (UScalar.lt_equiv _ _).2 (by omega)
    have hio : i.val < rows0.length := by omega
    have hir : i.val < rows.val.length := by rw [hc.len]; exact hio
    have hget := hc.get hio
    have hidx : Slice.index_usize rows i = ok rows0[i.val] := by
      rw [← hget]; simp [Slice.index_usize, List.getElem?_eq_getElem hir]
    have hmax : rows.val.length ≤ Usize.max := rows.property
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    have hmem : rows0[i.val] ∈ rows0.take len.val :=
      List.mem_iff_getElem.2 ⟨i.val, by simp; omega, by simp⟩
    rw [server.table.drop_key_offers_loop]
    simp only [hlt, ↓reduceIte, hidx, bind_ok, same_key_spec _ key (hrows _ hmem) hk]
    split
    · rename_i hb
      rw [hi1, bind_ok]
      have hskip := hc.skip hio (by simp only [DhcpServerTableR.keepOffer, same_key_spec _ key (hrows _ hmem) hk, Result.match.ok]; simpa using hb)
      exact ih rows kept i1 (by omega) (by omega) (by rw [hi1v, h1]; exact hskip)
    · rename_i hb
      have hk' : kept.val < rows.val.length := by have := hc.le; omega
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows kept rows0[i.val] hk')
      obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := kept) (y := 1#usize) (by have := hc.le; scalar_tac))
      rw [hs, bind_ok, hk1, bind_ok, hi1, bind_ok]
      have hkeep := hc.keep hio (by simp only [DhcpServerTableR.keepOffer, same_key_spec _ key (hrows _ hmem) hk, Result.match.ok]; simpa using hb)
      rw [← Slice.set_val_eq, ← hsv] at hkeep
      exact ih s k1 i1 (by omega) (by omega) (by rw [hk1v, hi1v, h1]; exact hkeep)

/-- `forget_offer` returns on a state whose held offers fit their arena and
hold keys of at most 255 octets. -/
theorem forget_offer_total (laws : Laws inst) (s : server.Server M B O D J)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255) (key : server.Key)
    (hk : key.length.val ≤ 255) :
    ∃ s', server.acknowledge.Server.forget_offer inst s key = ok s' := by
  unfold server.acknowledge.Server.forget_offer
  obtain ⟨so, back, href, ⟨hmut, -⟩⟩ := laws.offers s.arenas.offers
  rw [hmut, DhcpServerDraft.bind_ok₂]
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
    simp [viewOf, href]
  obtain ⟨⟨kept, rows'⟩, h⟩ := drop_key_offers_loop_total so.val s.offers_len key hk
    (by rw [← hview]; exact holen) (by intro o ho; apply hkeys; simpa [offersOf, hview] using ho)
    _ so 0#usize 0#usize rfl (by simp) (DhcpServerDrop.Compacted.start _ _)
  simp only [server.table.drop_key_offers, h, DhcpServerDraft.bind_ok₂]
  exact ⟨_, rfl⟩


end DhcpServerTotalRequest
