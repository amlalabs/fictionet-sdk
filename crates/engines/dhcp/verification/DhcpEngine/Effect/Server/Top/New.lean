import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Client.Base

/-! # `Server::new`, the one place proofs read it

`new config arenas now_ms restored`: no server when the clock is past
`LIMIT`, the configuration is not sound (`config::sound`), the joined arena
is under `JOINED_BYTES`, the declined arena has fewer rows than the pools
have addresses (`pool_addresses`), the places arena has fewer rows than the
pool addresses plus two list heads per pool, the restored bindings or declined
rows are not sound at the second `now_ms / 1000` (`bindings_sound`,
`declined_sound`), or more restored declined rows lie outside every pool
(`outside_rows`) than the arena keeps for them; else `build_places` populates
the free lists and returns the server.

Form: branching (nine outcomes). `NewRun` has one constructor per outcome
and `new_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D Pl J : Type}

/-- A run of `Server::new`, one constructor per outcome. -/
inductive NewRun (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (arenas : server.Arenas M B O D Pl J) (now : U64) (restored : server.Restored) :
    Option (server.Server M B O D Pl J) → Prop
  /-- The clock is past `LIMIT`. -/
  | late (past : now > 4611686018427387904#u64) : NewRun inst config arenas now restored none
  /-- The configuration is not sound. -/
  | unsound (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok false) :
      NewRun inst config arenas now restored none
  /-- The joined arena is under `JOINED_BYTES`. -/
  | small {sj : Slice U8} (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok true)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref arenas.joined = ok sj)
      (short : Slice.len sj < server.request.JOINED_BYTES) :
      NewRun inst config arenas now restored none
  /-- The declined arena has fewer rows than the pools have addresses. -/
  | few {sj : Slice U8} {sd : Slice server.Declined} {inside : U64}
      (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok true)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref arenas.joined = ok sj)
      (room : ¬ Slice.len sj < server.request.JOINED_BYTES)
      (declined : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref arenas.declined =
        ok sd)
      (pooled : server.config.pool_addresses config.pools = ok inside)
      (under : UScalar.cast .U64 (Slice.len sd) < inside) :
      NewRun inst config arenas now restored none
  /-- The places arena has fewer rows than `inside + 2 * pools.len`. -/
  | few_places {sj : Slice U8} {sd : Slice server.Declined} {spl : Slice server.places.Place}
      {inside left lists need : U64}
      (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok true)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref arenas.joined = ok sj)
      (room : ¬ Slice.len sj < server.request.JOINED_BYTES)
      (declined : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref arenas.declined =
        ok sd)
      (pooled : server.config.pool_addresses config.pools = ok inside)
      (enough : ¬ UScalar.cast .U64 (Slice.len sd) < inside)
      (outsideRows : UScalar.cast .U64 (Slice.len sd) - inside = ok left)
      (listCount : 2#u64 * UScalar.cast .U64 (Slice.len config.pools) = ok lists)
      (places : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref arenas.places = ok spl)
      (needed : inside + lists = ok need)
      (short_places : UScalar.cast .U64 (Slice.len spl) < need) :
      NewRun inst config arenas now restored none
  /-- The restored bindings are not sound. -/
  | bad_bindings {sj : Slice U8} {sd : Slice server.Declined} {spl : Slice server.places.Place}
      {inside left lists need secs : U64} {sb : Slice server.Binding}
      (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok true)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref arenas.joined = ok sj)
      (room : ¬ Slice.len sj < server.request.JOINED_BYTES)
      (declined : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref arenas.declined =
        ok sd)
      (pooled : server.config.pool_addresses config.pools = ok inside)
      (enough : ¬ UScalar.cast .U64 (Slice.len sd) < inside)
      (outsideRows : UScalar.cast .U64 (Slice.len sd) - inside = ok left)
      (listCount : 2#u64 * UScalar.cast .U64 (Slice.len config.pools) = ok lists)
      (places : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref arenas.places = ok spl)
      (needed : inside + lists = ok need)
      (enough_places : ¬ UScalar.cast .U64 (Slice.len spl) < need)
      (seconds : now / 1000#u64 = ok secs)
      (bindings : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref arenas.bindings =
        ok sb)
      (badRows : server.table.bindings_sound config sb restored.bindings secs = ok false) :
      NewRun inst config arenas now restored none
  /-- The restored declined rows are not sound. -/
  | bad_declined {sj : Slice U8} {sd : Slice server.Declined} {spl : Slice server.places.Place}
      {inside left lists need secs : U64} {sb : Slice server.Binding}
      (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok true)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref arenas.joined = ok sj)
      (room : ¬ Slice.len sj < server.request.JOINED_BYTES)
      (declined : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref arenas.declined =
        ok sd)
      (pooled : server.config.pool_addresses config.pools = ok inside)
      (enough : ¬ UScalar.cast .U64 (Slice.len sd) < inside)
      (outsideRows : UScalar.cast .U64 (Slice.len sd) - inside = ok left)
      (listCount : 2#u64 * UScalar.cast .U64 (Slice.len config.pools) = ok lists)
      (places : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref arenas.places = ok spl)
      (needed : inside + lists = ok need)
      (enough_places : ¬ UScalar.cast .U64 (Slice.len spl) < need)
      (seconds : now / 1000#u64 = ok secs)
      (bindings : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref arenas.bindings =
        ok sb)
      (goodRows : server.table.bindings_sound config sb restored.bindings secs = ok true)
      (badDeclined : server.table.declined_sound sd restored.declined secs = ok false) :
      NewRun inst config arenas now restored none
  /-- More restored declined rows outside every pool than the arena keeps. -/
  | crowded {sj : Slice U8} {sd : Slice server.Declined} {spl : Slice server.places.Place}
      {inside left lists need secs : U64} {sb : Slice server.Binding} {outside : Usize}
      (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok true)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref arenas.joined = ok sj)
      (room : ¬ Slice.len sj < server.request.JOINED_BYTES)
      (declined : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref arenas.declined =
        ok sd)
      (pooled : server.config.pool_addresses config.pools = ok inside)
      (enough : ¬ UScalar.cast .U64 (Slice.len sd) < inside)
      (outsideRows : UScalar.cast .U64 (Slice.len sd) - inside = ok left)
      (listCount : 2#u64 * UScalar.cast .U64 (Slice.len config.pools) = ok lists)
      (places : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref arenas.places = ok spl)
      (needed : inside + lists = ok need)
      (enough_places : ¬ UScalar.cast .U64 (Slice.len spl) < need)
      (seconds : now / 1000#u64 = ok secs)
      (bindings : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref arenas.bindings =
        ok sb)
      (goodRows : server.table.bindings_sound config sb restored.bindings secs = ok true)
      (goodDeclined : server.table.declined_sound sd restored.declined secs = ok true)
      (count : server.table.outside_rows sd restored.declined config.pools = ok outside)
      (over : outside > UScalar.cast .Usize left) :
      NewRun inst config arenas now restored none
  /-- Every check passes and `build_places` populates the free lists. -/
  | made {sj : Slice U8} {sd : Slice server.Declined} {spl : Slice server.places.Place}
      {inside left lists need secs : U64} {sb : Slice server.Binding} {outside : Usize}
      {built : server.Server M B O D Pl J}
      (inTime : ¬ now > 4611686018427387904#u64)
      (sound : server.config.sound config = ok true)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref arenas.joined = ok sj)
      (room : ¬ Slice.len sj < server.request.JOINED_BYTES)
      (declined : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref arenas.declined =
        ok sd)
      (pooled : server.config.pool_addresses config.pools = ok inside)
      (enough : ¬ UScalar.cast .U64 (Slice.len sd) < inside)
      (outsideRows : UScalar.cast .U64 (Slice.len sd) - inside = ok left)
      (listCount : 2#u64 * UScalar.cast .U64 (Slice.len config.pools) = ok lists)
      (places : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref arenas.places = ok spl)
      (needed : inside + lists = ok need)
      (enough_places : ¬ UScalar.cast .U64 (Slice.len spl) < need)
      (seconds : now / 1000#u64 = ok secs)
      (bindings : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref arenas.bindings =
        ok sb)
      (goodRows : server.table.bindings_sound config sb restored.bindings secs = ok true)
      (goodDeclined : server.table.declined_sound sd restored.declined secs = ok true)
      (count : server.table.outside_rows sd restored.declined config.pools = ok outside)
      (within : ¬ outside > UScalar.cast .Usize left)
      (built_places : server.upkeep.Server.build_places inst {
        now_ms := now
        bindings_len := restored.bindings
        offers_len := 0#usize
        declined_len := restored.declined
        declined_outside_max := UScalar.cast .Usize left
        heads := UScalar.cast .Usize inside
        config := config
        arenas := arenas } = ok built) :
      NewRun inst config arenas now restored (some built)

theorem new_to_run (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (arenas : server.Arenas M B O D Pl J) (now : U64) (restored : server.Restored)
    (r : Option (server.Server M B O D Pl J))
    (h : server.Server.new inst config arenas now restored = ok r) :
    NewRun inst config arenas now restored r := by
  unfold server.Server.new at h
  rw [DhcpEngineClient.limit_eq, bind_ok] at h
  split_ifs at h with hgt
  · cases ok_inj h; exact .late hgt
  obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h; exact .unsound hgt hb
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨sj, hsj, h⟩ := bind_ok_iff.1 h
  split_ifs at h with hjl
  · cases ok_inj h; exact .small hgt hb hsj hjl
  obtain ⟨sd, hsd, h⟩ := bind_ok_iff.1 h
  simp only [lift, bind_ok] at h
  obtain ⟨inside, hin, h⟩ := bind_ok_iff.1 h
  split_ifs at h with hlt
  · cases ok_inj h; exact .few hgt hb hsj hjl hsd hin hlt
  obtain ⟨i3, hi3, h⟩ := bind_ok_iff.1 h
  obtain ⟨lists, hlists, h⟩ := bind_ok_iff.1 h
  obtain ⟨spl, hspl, h⟩ := bind_ok_iff.1 h
  obtain ⟨need, hneed, h⟩ := bind_ok_iff.1 h
  split_ifs at h with hpl
  · cases ok_inj h
    exact .few_places hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl
  obtain ⟨z, hz, h⟩ := bind_ok_iff.1 h
  obtain ⟨sb, hsb, h⟩ := bind_ok_iff.1 h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.1 h
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h
    exact .bad_bindings hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := bind_ok_iff.1 h
  cases b2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h
    exact .bad_declined hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 hb2
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨outside, hout, h⟩ := bind_ok_iff.1 h
  split_ifs at h with hgt2
  · cases ok_inj h
    exact .crowded hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 hb2 hout hgt2
  obtain ⟨built, hbuilt, h⟩ := bind_ok_iff.1 h
  cases ok_inj h
  exact .made hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 hb2 hout hgt2 hbuilt

theorem new_of_run (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (arenas : server.Arenas M B O D Pl J) (now : U64) (restored : server.Restored)
    (r : Option (server.Server M B O D Pl J)) (hr : NewRun inst config arenas now restored r) :
    server.Server.new inst config arenas now restored = ok r := by
  unfold server.Server.new
  rw [DhcpEngineClient.limit_eq, bind_ok]
  cases hr with
  | late hgt => simp only [hgt, ↓reduceIte]
  | unsound hgt hb => simp only [hgt, ↓reduceIte, hb, bind_ok, Bool.false_eq_true]
  | small hgt hb hsj hjl => simp only [hgt, ↓reduceIte, hb, bind_ok, hsj, hjl]
  | few hgt hb hsj hjl hsd hin hlt =>
    simp only [hgt, ↓reduceIte, hb, bind_ok, hsj, hjl, hsd, lift, hin, hlt]
  | few_places hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl =>
    simp only [hgt, ↓reduceIte, hb, bind_ok, hsj, hjl, hsd, lift, hin, hlt, hi3, hlists, hspl,
      hneed, hpl]
  | bad_bindings hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 =>
    simp only [hgt, ↓reduceIte, hb, bind_ok, hsj, hjl, hsd, lift, hin, hlt, hi3, hlists, hspl,
      hneed, hpl, hz, hsb, hb1, Bool.false_eq_true]
  | bad_declined hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 hb2 =>
    simp only [hgt, ↓reduceIte, hb, bind_ok, hsj, hjl, hsd, lift, hin, hlt, hi3, hlists, hspl,
      hneed, hpl, hz, hsb, hb1, hb2, Bool.false_eq_true]
  | crowded hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 hb2 hout hgt2 =>
    simp only [hgt, ↓reduceIte, hb, bind_ok, hsj, hjl, hsd, lift, hin, hlt, hi3, hlists, hspl,
      hneed, hpl, hz, hsb, hb1, hb2, hout, hgt2]
  | made hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 hb2 hout hgt2 hbuilt =>
    simp only [hgt, ↓reduceIte, hb, bind_ok, hsj, hjl, hsd, lift, hin, hlt, hi3, hlists, hspl,
      hneed, hpl, hz, hsb, hb1, hb2, hout, hgt2, hbuilt]

/-- The effect lemma of `Server::new`. -/
theorem new_effect (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (arenas : server.Arenas M B O D Pl J) (now : U64) (restored : server.Restored)
    (r : Option (server.Server M B O D Pl J)) :
    server.Server.new inst config arenas now restored = ok r ↔
      NewRun inst config arenas now restored r :=
  ⟨new_to_run inst config arenas now restored r, new_of_run inst config arenas now restored r⟩

end DhcpEffect.Server
