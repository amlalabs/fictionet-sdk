import DhcpEngine.Effect.Client.CodesHas
import DhcpEngine.Effect.Server.Config.Leasing
import DhcpEngine.Effect.Server.Config.VendorValueSound
import DhcpEngine.Effect.Server.Returns.Layout
import DhcpEngine.Lemmas.Server.Answers
import DhcpEngine.Lemmas.Server.Bcast
import DhcpEngine.Lemmas.Server.Budget
import DhcpEngine.Lemmas.Server.CfgSound

/-! # `config::sound` returns on the configuration that the builder kept

Every span lies in the octets (`KeptRows`). The configured masks and broadcast addresses that
`budget` counts have four octets each, so they are no more than the octets that are kept. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect DhcpServerReplyCfg DhcpServerBcast DhcpServerBudget
open DhcpServerHostReq (codes_has_spec)
open DhcpEngineValues (host_address_spec usable_spec configuration_code_spec)

set_option autoImplicit false

namespace DhcpServerSetup

/-! ## The pools and the lists -/

private theorem pool_sound_returns (p : server.config.PoolRow) :
    ∃ r, server.config.pool_sound p = ok r := by
  simp only [server.config.pool_sound, host_address_spec, on_pool_eq, usable_spec, bind_ok]
  repeat' split
  all_goals exact ⟨_, rfl⟩

private theorem pools_answers (pools : Slice server.config.PoolRow) :
    Answers (server.config.pools_sound pools) := by
  have row : ∀ i hi, ∃ o, poolRefusal pools i hi = ok o ∧ o ≠ some (.Err .Allocation) := by
    intro i hi
    obtain ⟨r, sound⟩ := pool_sound_returns pools.val[i.val]
    obtain ⟨o, later, -⟩ := overlaps_later_find pools i hi
    obtain ⟨o1, leased, -⟩ := leasing_find pools pools.val[i.val].server_address
    simp only [poolRefusal, sound, later, leased, bind_ok]
    cases r <;> cases o <;> cases o1 <;> exact ⟨_, rfl, by simp⟩
  refine (pools_sound_scans pools).answers (fun i hi _ => (row i hi).imp fun _ is_ => is_.1)
    fun i hi run => ?_
  obtain ⟨o, answer, other⟩ := row i hi
  exact other (ok_inj (answer.symm.trans run))

private theorem param_sound_returns {c : server.config.Config} {code : U8}
    {sp : server.config.Span} (inside : SpanIn c.values sp) :
    ∃ r, server.config.param_sound c code sp = ok r := by
  obtain ⟨s, octets, same⟩ := octets_eq c.values sp inside
  simp only [server.config.param_sound, configuration_code_spec, octets, bind_ok]
  split
  · split
    · exact ⟨_, rfl⟩
    next short =>
    have short : ¬ server.config.PARAMETER_MOST.val < sp.length.val := short
    simp only [server.config.PARAMETER_MOST, UScalar.ofNatCore_val_eq] at short
    have size : s.val.length ≤ 255 := by rw [same, List.length_take]; omega
    rw [DhcpRfc.option_valid_rfc code s (by have := DhcpEncode.usize_max_ge_2_32; omega),
      vendor_value_sound_eq, DhcpRfc.encapsulated_rfc]
    repeat' first | split | simp only [bind_ok]
    all_goals exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

variable {s : server.setup.Settings} {c : server.config.Config}

private theorem explicit_answers (rows : KeptRows s c) :
    Answers (server.config.explicit_sound c) :=
  list_answers (explicit_sound_scans c) (fun i hi _ => by
    obtain ⟨p, -, row⟩ := setting_of rows.explicit (List.getElem_mem hi)
    exact param_sound_returns row.value.inside) (by simp)

private theorem clients_answers (rows : KeptRows s c) :
    Answers (server.config.clients_sound c) :=
  list_answers (clients_sound_scans c) (fun i hi _ => by
    obtain ⟨p, -, row⟩ := setting_of rows.clients (List.getElem_mem hi)
    obtain ⟨r, run⟩ := param_sound_returns (c := c) (code := c.clients.val[i.val].code)
      row.value.inside
    unfold server.config.client_sound
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · cases c.clients.val[i.val].key.kind <;> simp only [bind_ok, uncurry_apply_pair] <;> split <;>
        first | exact ⟨_, rfl⟩ | exact ⟨r, run⟩) (by simp)

private theorem classes_answers (rows : KeptRows s c) :
    Answers (server.config.classes_sound c) :=
  list_answers (classes_sound_scans c) (fun i hi _ => by
    obtain ⟨p, -, row⟩ := setting_of rows.classes (List.getElem_mem hi)
    simp only [server.config.class_sound, DhcpRfc.option_defined_rfc, bind_ok]
    split
    · exact param_sound_returns row.value.inside
    · exact ⟨_, rfl⟩) (by simp)

private theorem subnets_answers (rows : KeptRows s c) :
    Answers (server.config.subnets_sound c) :=
  list_answers (subnets_sound_scans c) (fun i hi _ => by
    obtain ⟨p, -, row⟩ := setting_of rows.subnets (List.getElem_mem hi)
    unfold server.config.subnet_sound
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact param_sound_returns row.value.inside) (by simp)

/-! ## The masks and the broadcast addresses -/

private theorem Kept.length_eq {values : Slice U8} {x : List U8} {sp : server.config.Span}
    (kept : Kept values x sp) : x.length = sp.length.val := by
  have inside := kept.inside
  unfold SpanIn at inside
  rw [← kept.octets, spanList, List.length_take, List.length_drop]
  omega

/-- Kept rows that `f` picks are no more than the octets of the list, if each has one. -/
private theorem picked_le {T K : Type} {R : T → K → Prop} {list : List T} {rows : List K}
    (kept : List.Forall₂ R list rows) (f : K → Bool) (bytes : T → Nat)
    (some_ : ∀ t k, R t k → k ∈ rows → f k = true → 1 ≤ bytes t) :
    (rows.filter f).length ≤ (list.map bytes).sum := by
  induction kept with
  | nil => simp
  | @cons t k list rows row _ ih =>
    have rest := ih fun t k row mem => some_ t k row (List.mem_cons_of_mem _ mem)
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · next picked =>
      have := some_ t k row List.mem_cons_self picked
      rw [List.length_cons]
      omega
    · omega

/-- The configured values of option 1 or 28 can be counted. -/
private theorem count_returns (rows : KeptRows s c) (ok_ : CfgRows c)
    (size : c.values.val.length = valueBytes s) (pool : Usize) {code : U8}
    (four : code = 28#u8 ∨ code = 1#u8) :
    ∃ n, server.budget.count_all c pool code = ok n ∧
      n.val = (allSpans c pool code).length := by
  have one {x : List U8} {code' : U8} {sp : server.config.Span} (kept : Kept c.values x sp)
      (param : ParamOk c code' sp) (same : code' = code) : 1 ≤ x.length := by
    subst same
    rw [kept.length_eq, span4 code' sp param four]
    decide
  have explicit := picked_le rows.explicit (fun r => r.code == code) paramBytes
    fun t k row mem picked => one row.value (ok_.explicit k mem) (by simpa using picked)
  have clients := picked_le rows.clients (fun r => r.pool == pool && r.code == code) clientBytes
    fun t k row mem picked => Nat.le_add_left_of_le
      (one row.value (ok_.clients k mem).param (by simp at picked; exact picked.2))
  have classes := picked_le rows.classes (fun r => r.code == code) classBytes
    fun t k row mem picked => Nat.le_add_left_of_le
      (one row.value (ok_.classes k mem).param (by simpa using picked))
  have subnets := picked_le rows.subnets (fun r => r.pool == pool && r.code == code) subnetBytes
    fun t k row mem picked =>
      one row.value (ok_.subnets k mem).param (by simp at picked; exact picked.2)
  have most := c.values.property
  obtain ⟨n, run, -⟩ := count_all_eq c pool code
    (by unfold countOf; unfold valueBytes at size; omega)
  exact ⟨n, run, count_all_spec c pool code n run⟩

/-- A configured mask or broadcast address can be read. -/
private theorem word_returns (ok_ : CfgRows c) {pool : Usize} {code : U8}
    (four : code = 28#u8 ∨ code = 1#u8) {i : Usize} (hi : i.val < (allSpans c pool code).length) :
    ∃ sp s w, server.budget.nth_span c pool code i = ok sp ∧
      server.config.octets c.values sp = ok s ∧ server.budget.word s = ok w := by
  have param := allSpans_ok c ok_ pool code _ (List.getElem_mem hi)
  obtain ⟨s, w, octets, word, -⟩ := word_spec c.values _ param.inside (span4 _ _ param four)
  exact ⟨_, s, w, nth_span_spec c pool code i hi, octets, word⟩

private theorem broadcast_returns (rows : KeptRows s c) (ok_ : CfgRows c)
    (size : c.values.val.length = valueBytes s) {pool : Usize}
    (inside : pool.val < c.pools.val.length) (b : U32) :
    ∃ r, server.budget.broadcast_legal c pool b = ok r := by
  obtain ⟨n, count, length⟩ := count_returns rows ok_ size pool (.inr rfl)
  simp only [server.budget.broadcast_legal, index_ok c.pools pool inside, count,
    DhcpOptionKind.legal_broadcast_spec, bind_ok]
  split
  · have loop := loop_returns (n := n.val) (by scalar_tac) (fun _ (_ : Bool) => True)
      (P := fun _ => True) (fun i acc => server.budget.broadcast_legal_loop c.pools c.values
        c.explicit c.clients c.classes c.subnets c.rules pool b n acc i) ?_ ?_ (i := 0#usize)
      (s := true) (Nat.zero_le _) trivial
    · exact loop.imp fun _ is_ => is_.1
    · intro i z acc hi next_ _
      obtain ⟨sp, s, w, span, octets, word⟩ :=
        word_returns ok_ (pool := pool) (.inr rfl) (length ▸ hi)
      have more : i < n := hi
      obtain ⟨r, legal⟩ : ∃ r, dhcp.legal_broadcast (some w) b = ok r :=
        ⟨_, DhcpOptionKind.legal_broadcast_spec _ _⟩
      refine .inr ⟨acc && r, ?_, trivial⟩
      rw [server.budget.broadcast_legal_loop, ite_eq_left more, span, bind_ok, octets, bind_ok,
        word, bind_ok, legal, bind_ok, next_, bind_ok]
    · intro i acc done _
      have over : ¬ i < n := by change ¬ i.val < n.val; omega
      rw [server.budget.broadcast_legal_loop, ite_eq_right over]
      exact ⟨_, rfl, trivial⟩
  · exact ⟨_, rfl⟩

private theorem configured_returns (rows : KeptRows s c) (ok_ : CfgRows c)
    (size : c.values.val.length = valueBytes s) {pool : Usize}
    (inside : pool.val < c.pools.val.length) :
    ∃ r, server.budget.configured_broadcasts_legal c pool = ok r := by
  obtain ⟨n, count, length⟩ := count_returns rows ok_ size pool (.inl rfl)
  simp only [server.budget.configured_broadcasts_legal, count, bind_ok]
  have loop := loop_returns (n := n.val) (by scalar_tac) (fun _ (_ : Bool) => True)
    (P := fun _ => True) (fun i acc => server.budget.configured_broadcasts_legal_loop c.pools
      c.values c.explicit c.clients c.classes c.subnets c.rules pool n i acc) ?_ ?_
    (i := 0#usize) (s := true) (Nat.zero_le _) trivial
  · exact loop.imp fun _ is_ => is_.1
  · intro i z acc hi next_ _
    obtain ⟨sp, s, w, span, octets, word⟩ :=
      word_returns ok_ (pool := pool) (.inl rfl) (length ▸ hi)
    obtain ⟨r, legal⟩ := broadcast_returns rows ok_ size inside w
    have more : i < n := hi
    refine .inr ⟨acc && r, ?_, trivial⟩
    rw [server.budget.configured_broadcasts_legal_loop, ite_eq_left more, span, bind_ok, octets,
      bind_ok, word, bind_ok, legal, bind_ok, next_, bind_ok]
  · intro i acc done _
    have over : ¬ i < n := by change ¬ i.val < n.val; omega
    rw [server.budget.configured_broadcasts_legal_loop, ite_eq_right over]
    exact ⟨_, rfl, trivial⟩

private theorem fits_answers (rows : KeptRows s c) (ok_ : CfgRows c)
    (size : c.values.val.length = valueBytes s) : Answers (server.budget.fits c) := by
  obtain ⟨n, bytes, -⟩ := reply_bytes_spec c ok_
  obtain ⟨o, broadcast⟩ := (illegal_broadcast_scans c).returns fun i hi _ => by
    obtain ⟨x, first⟩ := configured_returns rows ok_ size hi
    obtain ⟨y, second⟩ : ∃ y, server.budget.default_broadcast_legal c i = ok y := by
      simp only [server.budget.default_broadcast_legal, codes_has_spec, bind_ok]
      split
      · simp only [index_ok c.pools i hi, DhcpEffect.broadcast_address_eq, bind_ok]
        exact broadcast_returns rows ok_ size hi _
      · exact ⟨_, rfl⟩
    exact ⟨_, by rw [poolBroadcasts, first, bind_ok, second, bind_ok]⟩
  simp only [server.budget.fits, bytes, bind_ok]
  split
  · exact .err (by simp)
  · rw [broadcast, bind_ok]
    cases o with
    | none => exact .ok_ _
    | some => exact .err (by simp)

theorem sound_answers (rows : KeptRows s c) (rules : RulesOf s c.rules)
    (size : c.values.val.length = valueBytes s) : Answers (server.config.sound c) := by
  unfold server.config.sound
  refine .try (pools_answers _) fun _ pools => ?_
  refine .try (explicit_answers rows) fun _ explicit => ?_
  refine .try (clients_answers rows) fun _ clients => ?_
  refine .try (classes_answers rows) fun _ classes => ?_
  refine .try (subnets_answers rows) fun _ subnets => ?_
  exact fits_answers rows (cfgRows_of rows rules ⟨pools, explicit, clients, classes, subnets⟩) size

end DhcpServerSetup
