import FictionetEngineDhcp.Groups.Client_collect
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build

/-! # `Client::collect`, the one place proofs read it

Form: Run + iff (`CollectRun`, `collect_effect`).

`collect` writes the offer (the message and its server) to row `offer_count`
when a row is free and counts it (`CollectRow`), and opens the collection window, `collect_milliseconds`
from now, when none is running. `collect_effect` states a run as
`CollectRun`. It is the only proof that unfolds `Client.collect`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The offer count and the rows after `collect` writes the offer to `rows`. -/
inductive CollectRow (count : Usize) (rows : Slice (Option (Offer B))) (m : Received B)
    (server : core.net.ip_addr.Ipv4Addr) : Usize × Slice (Option (Offer B)) → Prop
  | written {k : Usize} (room : count.val < rows.val.length) (next : count + 1#usize = ok k) :
      CollectRow count rows m server (k, rows.set count (some (DhcpBuild.offer m server)))
  | full (full : ¬ count.val < rows.val.length) : CollectRow count rows m server (count, rows)

/-- A run of `Client::collect`: one constructor per outcome. -/
inductive CollectRun (c : Client B M O Q V W S) (m : Received B)
  (server : core.net.ip_addr.Ipv4Addr) :
    Client B M O Q V W S → Prop
  | opened {rows a : Slice (Option (Offer B))} {back : Slice (Option (Offer B)) → O} {k : Usize}
      {t : U64}
      (view : inst.coreconvertAsMutSelf_OffersSliceOptionOfferInst.as_mut c.offers = ok (rows, back))
      (row : CollectRow c.offer_count rows m server (k, a)) (idle : c.choose_at = none)
      (window : c.now + c.config.collect_milliseconds = ok t) :
      CollectRun c m server { c with choose_at := some t, offer_count := k, offers := back a }
  | running {rows a : Slice (Option (Offer B))} {back : Slice (Option (Offer B)) → O} {k : Usize}
      {x : U64}
      (view : inst.coreconvertAsMutSelf_OffersSliceOptionOfferInst.as_mut c.offers = ok (rows, back))
      (row : CollectRow c.offer_count rows m server (k, a)) (open_ : c.choose_at = some x) :
      CollectRun c m server { c with choose_at := some x, offer_count := k, offers := back a }

/-- Writing to a free row, as `collect` does it. -/
private theorem write_ok {count : Usize} {rows : Slice (Option (Offer B))}
    (offer : Option (Offer B)) (room : count.val < rows.val.length) :
    ∃ old back, Slice.index_mut_usize rows count = ok (old, back) ∧
      Slice.update (back old) count offer = ok (rows.set count offer) := by
  refine ⟨rows.val[count.val], fun x => rows.set count x, ?_, ?_⟩
  · simp [Slice.index_mut_usize, Slice.index_usize, List.getElem?_eq_getElem room]
  · simp [Slice.update, room, Slice.eq_iff]

/-- The effect lemma of `Client::collect`. -/
theorem collect_effect (c c' : Client B M O Q V W S) (m : Received B)
    (server : core.net.ip_addr.Ipv4Addr) :
    Client.collect asRef cl inst c m server = ok c' ↔ CollectRun inst c m server c' := by
  unfold Client.collect
  constructor
  · intro h
    obtain ⟨⟨rows, back⟩, view, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    obtain ⟨⟨k, a⟩, hr, h⟩ := bind_eq_ok.mp h
    have row : CollectRow c.offer_count rows m server (k, a) := by
      by_cases hlt : c.offer_count < Slice.len rows
      · have room : c.offer_count.val < rows.val.length := by simpa using hlt
        rw [ite_eq_left hlt] at hr
        obtain ⟨_, _, index, update⟩ := write_ok (some { message := m, server }) room
        simp only [index, bind_ok, uncurry_apply_pair, update] at hr
        obtain ⟨k', hk, hr⟩ := bind_eq_ok.mp hr
        rw [← ok_inj hr]
        exact .written room hk
      · rw [ite_eq_right hlt] at hr
        rw [← ok_inj hr]
        exact .full (by simpa using hlt)
    cases hch : c.choose_at with
    | none =>
      rw [hch] at h
      obtain ⟨t, ht, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .opened view row hch ht
    | some x =>
      rw [hch] at h
      rw [← ok_inj h]
      exact .running view row hch
  · rintro (⟨view, row, hch, ht⟩ | ⟨view, row, hch⟩) <;>
      refine bind_eq_ok.mpr ⟨_, view, ?_⟩ <;>
      rcases row with ⟨room, next⟩ | ⟨full⟩
    · obtain ⟨_, _, index, update⟩ := write_ok (some { message := m, server }) room
      simp [room, index, update, next, hch, ht]
    · simp [full, hch, ht]
    · obtain ⟨_, _, index, update⟩ := write_ok (some { message := m, server }) room
      simp [room, index, update, next, hch]
    · simp [full, hch]

end DhcpEffect
