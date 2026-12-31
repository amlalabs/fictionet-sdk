import DhcpEngine.Effect.Server.Returns.Keep
import DhcpEngine.Effect.Server.Returns.Layout
import DhcpEngine.Effect.Server.Returns.Restore
import DhcpEngine.Effect.Server.Returns.Rules
import DhcpEngine.Effect.Server.Returns.Sound
import DhcpEngine.Effect.Server.State.BuildIn
import DhcpEngine.Lemmas.Server.Places.Inv

/-! # `Builder::build_in` returns, and does not blame the allocator -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerSetup

set_option autoImplicit false

namespace DhcpServerBuild

variable {A M B O D Pl J Po Va Pa Cl Cs Su : Type}

private theorem fits_answers {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    (laws : MemoryLaws inst) (l : server.builder.Layout)
    (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su) :
    Answers (server.builder.fits inst l arenas) := by
  obtain ⟨_, -, view0, -, -⟩ := laws.bindings arenas.bindings
  obtain ⟨_, -, view1, -, -⟩ := laws.offers arenas.offers
  obtain ⟨_, -, view2, -, -⟩ := laws.declined arenas.declined
  obtain ⟨_, -, view3, -, -⟩ := laws.places arenas.places
  obtain ⟨_, -, view4, -, -⟩ := laws.joined arenas.joined
  obtain ⟨_, -, view5, -, -⟩ := laws.pools arenas.pools
  obtain ⟨_, -, view6, -, -⟩ := laws.values arenas.values
  obtain ⟨_, -, view7, -, -⟩ := laws.parameters arenas.parameters
  obtain ⟨_, -, view8, -, -⟩ := laws.clients arenas.client_parameters
  obtain ⟨_, -, view9, -, -⟩ := laws.classes arenas.class_parameters
  obtain ⟨_, -, view10, -, -⟩ := laws.subnets arenas.subnet_parameters
  simp only [server.builder.fits, view0, view1, view2, view3, view4, view5, view6, view7, view8,
    view9, view10, bind_ok]
  exact (fits_loop_scans _).answers (fun _ _ _ => ⟨_, rfl⟩) fun i hi => by
    simp only [lengthRefusal]
    split <;> simp

theorem build_in_answers {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    (laws : MemoryLaws inst) (b : server.builder.Builder A)
    (prefixes : ∀ p ∈ b.settings.pools.val, ∀ octets, p.network.address = .V4 octets →
      p.network.length.val ≤ 32) (now : fictionet_core.Time)
    (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su) :
    Answers (server.builder.Builder.build_in inst b now arenas) := by
  unfold server.builder.Builder.build_in
  obtain ⟨refused, -⟩ | ⟨l, layout, values_⟩ := layout_cases b
  · rw [refused, bind_ok, Library.result_branch_err, bind_ok]
    dsimp only
    rw [Library.result_residual_same]
    exact .err (by simp)
  rw [layout, bind_ok, Library.result_branch_ok]
  dsimp only
  simp only [DhcpEngineClient.limit_eq, bind_ok]
  split
  · exact .err (by simp)
  refine .try (rules_answers _) fun rules rules_ => ?_
  refine .try (fits_answers laws l arenas) fun _ fits => ?_
  replace layout := layout_ok layout
  replace fits := fits_ok fits
  obtain ⟨s0, back0, mut0, -⟩ := opens laws.pools arenas.pools
  obtain ⟨s1, back1, mut1, -⟩ := opens laws.values arenas.values
  obtain ⟨s2, back2, mut2, -⟩ := opens laws.parameters arenas.parameters
  obtain ⟨s3, back3, mut3, -⟩ := opens laws.clients arenas.client_parameters
  obtain ⟨s4, back4, mut4, -⟩ := opens laws.classes arenas.class_parameters
  obtain ⟨s5, back5, mut5, -⟩ := opens laws.subnets arenas.subnet_parameters
  obtain ⟨⟨r, z0, z1, z2, z3, z4, z5⟩, keep, other⟩ := keep_returns prefixes
    (table_size laws.pools mut0 fits.pools layout.pools)
    (table_size laws.values mut1 fits.values values_)
    (table_size laws.parameters mut2 fits.parameters layout.parameters)
    (table_size laws.clients mut3 fits.clients layout.client_parameters)
    (table_size laws.classes mut4 fits.classes layout.class_parameters)
    (table_size laws.subnets mut5 fits.subnets layout.subnet_parameters)
  simp only [mut0, mut1, mut2, mut3, mut4, mut5, keep, bind_ok, uncurry_apply_pair]
  cases r with
  | Err e =>
    simp only [Library.result_branch_err, Library.result_residual_same, bind_ok]
    exact .err (by simpa using other)
  | Ok u =>
  obtain ⟨view, rows, size⟩ :=
    keep_view laws layout fits mut0 mut1 mut2 mut3 mut4 mut5 keep rules
  simp only [Library.result_branch_ok, view, bind_ok]
  refine .try (sound_answers rows (rules_ok rules_) (size.trans values_)) fun _ sound => ?_
  have config_ := cfgOk_of rows (rules_ok rules_) ((sound_true _).1 sound)
  have count := poolCount_kept rows
  have sum := DhcpServerPlacesInv.poolSum_eq_poolCount _ config_
  have pools := rows.pools.length_eq
  have declined := layout.declined
  have places := layout.places
  obtain ⟨heads, sub, first, -⟩ := ok_of_spec
    (Usize.sub_spec (x := l.declined) (y := b.limits.declined) (by omega))
  obtain ⟨⟨r, state⟩, restore, other⟩ := DhcpServerRestore.restore_returns laws.toLaws
    (s := started b now arenas heads)
    (config := ⟨z0, z1, z2, z3, z4, z5, rules⟩) (by dsimp only at *; omega)
    (by have := fits.places; dsimp only at *; omega) b.settings.bindings b.settings.declined
  simp only [sub, restore, bind_ok, uncurry_apply_pair]
  cases r with
  | Err e =>
    simp only [Library.result_branch_err, Library.result_residual_same, bind_ok]
    exact .err (by simpa using other)
  | Ok u =>
    simp only [Library.result_branch_ok, bind_ok]
    exact .ok_ _

end DhcpServerBuild
