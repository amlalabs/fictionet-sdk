import DhcpEngine.Lemmas.Server.Draft

/-! # What `config::sound` establishes (`engines/dhcp/src/server/config.rs`)

`Server::new` runs only on a configuration `sound` accepts. `cfg_of_sound`
reads its checks back as `CfgOk`: every pool's subnet number is its own
under its mask and no two pools overlap, every configured parameter is a
configuration code other than T1 and T2 whose value lies in `values`, is at
most 255 octets and meets RFC 2132 (`option_valid`), the keys and classes
lie in `values`, the client identifiers the server keeps are at most 255
octets, the keepalive interval is at least two hours, 'sname' and 'file'
fit their fields with no NUL, the vendor rules (`vendor_sound`) and
`budget::fits` hold. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft

namespace DhcpServerReplyCfg

/-- A span lies in `values`. -/
def SpanIn (values : Slice U8) (sp : server.config.Span) : Prop :=
  sp.start.val + sp.length.val ≤ values.val.length

/-- What `param_sound` checks of a configured parameter. -/
structure ParamOk (values : Slice U8) (code : U8) (sp : server.config.Span) : Prop where
  config : Dhcp.isConfigParam (oct code) = true
  not58 : code ≠ 58#u8
  not59 : code ≠ 59#u8
  inside : SpanIn values sp
  len : sp.length.val ≤ 255
  valid : ∀ s, server.config.octets values sp = ok s → dhcp.option_valid code s = ok true

/-- The facts `sound` establishes. -/
structure CfgOk (c : server.config.Config) : Prop where
  network : ∀ i (hi : i < c.pools.val.length),
    (c.pools.val[i].network &&& c.pools.val[i].mask) = c.pools.val[i].network
  disjoint : ∀ i j (hi : i < c.pools.val.length) (hj : j < c.pools.val.length), i < j →
    (c.pools.val[i].network &&& c.pools.val[j].mask) ≠ c.pools.val[j].network ∧
    (c.pools.val[j].network &&& c.pools.val[i].mask) ≠ c.pools.val[i].network
  explicit : ∀ r ∈ c.explicit.val, ParamOk c.values r.code r.value
  clients : ∀ r ∈ c.clients.val, r.pool.val < c.pools.val.length ∧
    SpanIn c.values r.key.octets ∧ ParamOk c.values r.code r.value
  classes : ∀ r ∈ c.classes.val, SpanIn c.values r.class ∧ ParamOk c.values r.code r.value
  subnets : ∀ r ∈ c.subnets.val, r.pool.val < c.pools.val.length ∧
    ParamOk c.values r.code r.value
  idmax : c.client_id_bytes_max.val ≤ 255
  keepalive : 7200 ≤ c.host.keepalive_interval_seconds.val
  sname : c.server_name.val.length ≤ 63 ∧ ∀ x ∈ c.server_name.val, x ≠ 0#u8
  file : c.boot_file.val.length ≤ 127 ∧ ∀ x ∈ c.boot_file.val, x ≠ 0#u8
  vendor : server.config.vendor_sound c = ok true
  fits : server.budget.fits c = ok true

/-! ## The checks, one by one -/

theorem lt_len {α : Type} (i : Usize) (s : Slice α) (h : i.val < s.val.length) :
    i < Slice.len s := by
  change i.val < (Slice.len s).val; simp; omega

theorem not_lt_len {α : Type} (i : Usize) (s : Slice α) (h : ¬ i.val < s.val.length) :
    ¬ i < Slice.len s := by
  change ¬ i.val < (Slice.len s).val; simp; omega

theorem succ_ok (i : Usize) (s : Nat) (h : i.val < s) (hs : s ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
    (by simp; omega))
  exact ⟨j, hj, by rw [hjv]; simp⟩

theorem slice_max {α : Type} (s : Slice α) : s.val.length ≤ Usize.max := by
  scalar_tac

theorem param_sound_spec (values : Slice U8) (code : U8) (sp : server.config.Span)
    (h : server.config.param_sound values code sp = ok true) : ParamOk values code sp := by
  unfold server.config.param_sound at h
  obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
  rw [DhcpEngineValues.configuration_code_spec, Result.ok.injEq] at hb
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have hcfg : Dhcp.isConfigParam (oct code) = true := by
    have := hb
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    exact this.1.1
  by_cases h58 : code = 58#u8
  · simp [h58] at h
  by_cases h59 : code = 59#u8
  · simp [h59] at h
  simp only [h58, h59, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
  unfold server.config.inside at h
  have hle : ¬ (sp.start > Slice.len values) ∨ sp.start > Slice.len values := by tauto
  rcases hle with hle | hle
  · simp only [hle, ↓reduceIte] at h
    have hs : sp.start.val ≤ values.val.length := by
      have : ¬ (values.val.length < sp.start.val) := by
        intro hc; apply hle; change (Slice.len values).val < sp.start.val; simp; omega
      omega
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len values)
      (y := sp.start) (by simp; omega))
    rw [hi2, bind_ok] at h
    have hi2' : i2.val = values.val.length - sp.start.val := by rw [hi2v.1]; simp
    by_cases hin : sp.length ≤ i2
    · have hin' : sp.length.val ≤ i2.val := hin
      simp only [hin, decide_true] at h
      by_cases h255 : sp.length > 255#usize
      · simp [h255] at h
      · simp only [h255, ↓reduceIte] at h
        have hl : sp.length.val ≤ 255 := by
          have : ¬ (255 < sp.length.val) := h255
          omega
        refine {
          config := hcfg, not58 := h58, not59 := h59,
          inside := by unfold SpanIn; omega, len := hl, valid := fun s hs => ?_ }
        simp only [↓reduceIte, hs, bind_ok] at h
        exact h
    · simp [hin] at h
  · simp [hle] at h

/-- `no_nul`: no octet is 0. -/
theorem no_nul_loop_spec (text : Slice U8) :
    ∀ n (i : Usize), text.val.length - i.val = n →
      server.config.no_nul_loop text i = ok true → ∀ j (hj : j < text.val.length), i.val ≤ j →
        text.val[j] ≠ 0#u8 := by
  intro n
  induction n with
  | zero => intro i hn _ j hj hij; omega
  | succ n ih =>
    intro i hn h j hj hij
    have hi : i.val < text.val.length := by omega
    rw [server.config.no_nul_loop] at h
    simp only [lt_len i text hi, ↓reduceIte, DhcpEncode.slice_idx text i hi, bind_ok] at h
    by_cases h0 : text.val[i.val] = 0#u8
    · simp [h0] at h
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨i3, hi3, hi3v⟩ := succ_ok i text.val.length hi (slice_max text)
      rw [hi3, bind_ok] at h
      by_cases hji : j = i.val
      · subst hji; exact h0
      · exact ih i3 (by omega) h j hj (by omega)

theorem no_nul_spec (text : Slice U8) (h : server.config.no_nul text = ok true) :
    ∀ x ∈ text.val, x ≠ 0#u8 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact no_nul_loop_spec text _ 0#usize rfl h j hj (by simp)

theorem inside_spec (arena : Slice U8) (sp : server.config.Span)
    (h : server.config.inside arena sp = ok true) : SpanIn arena sp := by
  unfold server.config.inside at h
  by_cases hle : sp.start > Slice.len arena
  · simp [hle] at h
  · simp only [hle, ↓reduceIte] at h
    have hs : sp.start.val ≤ arena.val.length := by
      have : ¬ (arena.val.length < sp.start.val) := by
        intro hc; apply hle; change (Slice.len arena).val < sp.start.val; simp; omega
      omega
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len arena)
      (y := sp.start) (by simp; omega))
    rw [hi2, bind_ok, Result.ok.injEq] at h
    have hi2' : i2.val = arena.val.length - sp.start.val := by rw [hi2v.1]; simp
    have : sp.length.val ≤ i2.val := of_decide_eq_true h
    unfold SpanIn; omega

theorem explicit_loop_spec (vals : Slice U8) (s : Slice server.config.Param) :
    ∀ n (i : Usize), s.val.length - i.val = n →
      server.config.explicit_sound_loop vals s i = ok true →
      ∀ j (hj : j < s.val.length), i.val ≤ j → ParamOk vals s.val[j].code s.val[j].value := by
  intro n
  induction n with
  | zero => intro i hn _ j hj hij; omega
  | succ n ih =>
    intro i hn h j hj hij
    have hi : i.val < s.val.length := by omega
    rw [server.config.explicit_sound_loop] at h
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok] at h
    obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
    cases b
    · simp at h
    · simp only [↓reduceIte] at h
      obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
      rw [hi2, bind_ok] at h
      by_cases hji : j = i.val
      · subst hji; exact param_sound_spec _ _ _ hb
      · exact ih i2 (by omega) h j hj (by omega)

theorem clients_loop_spec (pools : Slice server.config.Pool) (vals : Slice U8)
    (s : Slice server.config.ClientParam) :
    ∀ n (i : Usize), s.val.length - i.val = n →
      server.config.clients_sound_loop pools vals s i = ok true →
      ∀ j (hj : j < s.val.length), i.val ≤ j →
        s.val[j].pool.val < pools.val.length ∧ SpanIn vals s.val[j].key.octets ∧
        ParamOk vals s.val[j].code s.val[j].value := by
  intro n
  induction n with
  | zero => intro i hn _ j hj hij; omega
  | succ n ih =>
    intro i hn h j hj hij
    have hi : i.val < s.val.length := by omega
    rw [server.config.clients_sound_loop] at h
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok] at h
    by_cases hp : s.val[i.val].pool >= Slice.len pools
    · simp [hp] at h
    · simp only [hp, ↓reduceIte] at h
      have hpl : s.val[i.val].pool.val < pools.val.length := by
        have : ¬ ((Slice.len pools).val ≤ s.val[i.val].pool.val) := hp
        simp at this; omega
      obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
      cases b
      · simp at h
      · simp only [↓reduceIte] at h
        obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
        cases b1
        · simp at h
        · simp only [↓reduceIte] at h
          obtain ⟨i3, hi3, hi3v⟩ := succ_ok i s.val.length hi (slice_max s)
          rw [hi3, bind_ok] at h
          by_cases hji : j = i.val
          · subst hji; exact ⟨hpl, inside_spec _ _ hb, param_sound_spec _ _ _ hb1⟩
          · exact ih i3 (by omega) h j hj (by omega)

theorem classes_loop_spec (vals : Slice U8) (s : Slice server.config.ClassParam) :
    ∀ n (i : Usize), s.val.length - i.val = n →
      server.config.classes_sound_loop vals s i = ok true →
      ∀ j (hj : j < s.val.length), i.val ≤ j →
        SpanIn vals s.val[j].class ∧ ParamOk vals s.val[j].code s.val[j].value := by
  intro n
  induction n with
  | zero => intro i hn _ j hj hij; omega
  | succ n ih =>
    intro i hn h j hj hij
    have hi : i.val < s.val.length := by omega
    rw [server.config.classes_sound_loop] at h
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok] at h
    obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
    cases b
    · simp at h
    · simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
      cases b1
      · simp at h
      · simp only [↓reduceIte] at h
        obtain ⟨i3, hi3, hi3v⟩ := succ_ok i s.val.length hi (slice_max s)
        rw [hi3, bind_ok] at h
        by_cases hji : j = i.val
        · subst hji; exact ⟨inside_spec _ _ hb, param_sound_spec _ _ _ hb1⟩
        · exact ih i3 (by omega) h j hj (by omega)

theorem subnets_loop_spec (pools : Slice server.config.Pool) (vals : Slice U8)
    (s : Slice server.config.SubnetParam) :
    ∀ n (i : Usize), s.val.length - i.val = n →
      server.config.subnets_sound_loop pools vals s i = ok true →
      ∀ j (hj : j < s.val.length), i.val ≤ j →
        s.val[j].pool.val < pools.val.length ∧ ParamOk vals s.val[j].code s.val[j].value := by
  intro n
  induction n with
  | zero => intro i hn _ j hj hij; omega
  | succ n ih =>
    intro i hn h j hj hij
    have hi : i.val < s.val.length := by omega
    rw [server.config.subnets_sound_loop] at h
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok] at h
    by_cases hp : s.val[i.val].pool >= Slice.len pools
    · simp [hp] at h
    · simp only [hp, ↓reduceIte] at h
      have hpl : s.val[i.val].pool.val < pools.val.length := by
        have : ¬ ((Slice.len pools).val ≤ s.val[i.val].pool.val) := hp
        simp at this; omega
      obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
      cases b
      · simp at h
      · simp only [↓reduceIte] at h
        obtain ⟨i3, hi3, hi3v⟩ := succ_ok i s.val.length hi (slice_max s)
        rw [hi3, bind_ok] at h
        by_cases hji : j = i.val
        · subst hji; exact ⟨hpl, param_sound_spec _ _ _ hb⟩
        · exact ih i3 (by omega) h j hj (by omega)

theorem pool_sound_network (p : server.config.Pool) (h : server.config.pool_sound p = ok true) :
    (p.network &&& p.mask) = p.network := by
  unfold server.config.pool_sound at h
  obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
  cases b
  · simp at h
  · simp only [↓reduceIte, lift, bind_ok] at h
    by_contra hne
    have : ((p.network &&& p.mask) != p.network) = true := by simpa using hne
    simp [this] at h

theorem overlap_false (a b : server.config.Pool) (h : server.config.overlap a b = ok false) :
    (a.network &&& b.mask) ≠ b.network ∧ (b.network &&& a.mask) ≠ a.network := by
  unfold server.config.overlap at h
  simp only [lift, bind_ok, Result.ok.injEq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact h

theorem overlaps_loop_spec (pools : Slice server.config.Pool) (i : Usize)
    (hi : i.val < pools.val.length) :
    ∀ n (j : Usize), pools.val.length - j.val = n →
      server.config.overlaps_later_loop pools i j = ok false →
      ∀ k (hk : k < pools.val.length), j.val ≤ k →
        (pools.val[i.val].network &&& pools.val[k].mask) ≠ pools.val[k].network ∧
        (pools.val[k].network &&& pools.val[i.val].mask) ≠ pools.val[i.val].network := by
  intro n
  induction n with
  | zero => intro j hn _ k hk hjk; omega
  | succ n ih =>
    intro j hn h k hk hjk
    have hj : j.val < pools.val.length := by omega
    rw [server.config.overlaps_later_loop] at h
    simp only [lt_len j pools hj, ↓reduceIte, DhcpEncode.slice_idx pools i hi,
      DhcpEncode.slice_idx pools j hj, bind_ok] at h
    obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨j1, hj1, hj1v⟩ := succ_ok j pools.val.length hj (slice_max pools)
      rw [hj1, bind_ok] at h
      by_cases hkj : k = j.val
      · subst hkj; exact overlap_false _ _ hb
      · exact ih j1 (by omega) h k hk (by omega)
    · simp at h

theorem pools_loop_spec (pools : Slice server.config.Pool) :
    ∀ n (i : Usize), pools.val.length - i.val = n →
      server.config.pools_sound_loop pools i = ok true →
      ∀ j (hj : j < pools.val.length), i.val ≤ j →
        (pools.val[j].network &&& pools.val[j].mask) = pools.val[j].network ∧
        ∀ k (hk : k < pools.val.length), j < k →
          (pools.val[j].network &&& pools.val[k].mask) ≠ pools.val[k].network ∧
          (pools.val[k].network &&& pools.val[j].mask) ≠ pools.val[j].network := by
  intro n
  induction n with
  | zero => intro i hn _ j hj hij; omega
  | succ n ih =>
    intro i hn h j hj hij
    have hi : i.val < pools.val.length := by omega
    rw [server.config.pools_sound_loop] at h
    simp only [lt_len i pools hi, ↓reduceIte, DhcpEncode.slice_idx pools i hi, bind_ok] at h
    obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
    cases b
    · simp at h
    · simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b2, -, h⟩ := DhcpEncode.bind_eq_ok h
        cases b2
        case true => simp at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i2, hi2, hi2v⟩ := succ_ok i pools.val.length hi (slice_max pools)
        rw [hi2, bind_ok] at h
        by_cases hji : j = i.val
        · subst hji
          refine ⟨pool_sound_network _ hb, fun k hk hjk => ?_⟩
          unfold server.config.overlaps_later at hb1
          obtain ⟨j0, hj0, hj0v⟩ := succ_ok i pools.val.length hi (slice_max pools)
          rw [hj0, bind_ok] at hb1
          exact overlaps_loop_spec pools i hi _ j0 rfl hb1 k hk (by omega)
        · exact ih i2 (by omega) h j hj (by omega)
      · simp at h

theorem settings_spec (c : server.config.Config) (h : server.config.settings_sound c = ok true) :
    c.client_id_bytes_max.val ≤ 255 ∧ 7200 ≤ c.host.keepalive_interval_seconds.val := by
  unfold server.config.settings_sound at h
  obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := DhcpEncode.bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨lim, hlim, h⟩ := DhcpEncode.bind_eq_ok h
  by_cases h1 : c.offer_hold_ms > lim
  · simp [h1] at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : c.client_id_bytes_max > 255#usize
  · simp [h2] at h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : c.host.keepalive_interval_seconds < 7200#u32
  · simp [h3] at h
  have h2' : ¬ (255 < c.client_id_bytes_max.val) := h2
  have h3' : ¬ (c.host.keepalive_interval_seconds.val < 7200) := h3
  exact ⟨by omega, by omega⟩

theorem boot_spec (c : server.config.Config) (h : server.config.boot_sound c = ok true) :
    (c.server_name.val.length ≤ 63 ∧ ∀ x ∈ c.server_name.val, x ≠ 0#u8) ∧
    (c.boot_file.val.length ≤ 127 ∧ ∀ x ∈ c.boot_file.val, x ≠ 0#u8) := by
  unfold server.config.boot_sound at h
  by_cases h1 : Slice.len c.server_name > 63#usize
  · simp [h1] at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : Slice.len c.boot_file > 127#usize
  · simp [h2] at h
  simp only [h2, ↓reduceIte] at h
  obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have h1' : ¬ (63 < (Slice.len c.server_name).val) := h1
  have h2' : ¬ (127 < (Slice.len c.boot_file).val) := h2
  simp only [Slice.len_val, Slice.length] at h1' h2'
  exact ⟨⟨by omega, no_nul_spec _ hb⟩, ⟨by omega, no_nul_spec _ h⟩⟩

/-- `sound` establishes `CfgOk`. -/
theorem cfg_of_sound (c : server.config.Config) (h : server.config.sound c = ok true) : CfgOk c := by
  unfold server.config.sound at h
  obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := DhcpEncode.bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b3, hb3, h⟩ := DhcpEncode.bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b4, hb4, h⟩ := DhcpEncode.bind_eq_ok h
  cases b4
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b5, hb5, h⟩ := DhcpEncode.bind_eq_ok h
  cases b5
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b6, hb6, h⟩ := DhcpEncode.bind_eq_ok h
  cases b6
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b7, hb7, h⟩ := DhcpEncode.bind_eq_ok h
  cases b7
  · simp at h
  simp only [↓reduceIte] at h
  have hp := pools_loop_spec c.pools _ 0#usize rfl hb
  obtain ⟨hid, hka⟩ := settings_spec c hb1
  obtain ⟨hsn, hfl⟩ := boot_spec c hb2
  refine {
    network := fun i hi => (hp i hi (by simp)).1,
    disjoint := fun i j hi hj hij => (hp i hi (by simp)).2 j hj hij,
    explicit := ?_, clients := ?_, classes := ?_, subnets := ?_,
    idmax := hid, keepalive := hka, sname := hsn, file := hfl, vendor := hb7, fits := h }
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact explicit_loop_spec c.values c.explicit _ 0#usize rfl hb3 j hj (by simp)
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact clients_loop_spec c.pools c.values c.clients _ 0#usize rfl hb4 j hj (by simp)
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact classes_loop_spec c.values c.classes _ 0#usize rfl hb5 j hj (by simp)
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact subnets_loop_spec c.pools c.values c.subnets _ 0#usize rfl hb6 j hj (by simp)

end DhcpServerReplyCfg
