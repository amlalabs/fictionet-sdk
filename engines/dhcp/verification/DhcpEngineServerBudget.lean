import DhcpEngineServerInformFacts

/-! # What `budget::sizes_fit` establishes (`engines/dhcp/src/server/budget.rs`)

`sizes_fit` sums, over the codes 1 to 254, the octets the longest value
any rule can select for the code takes in a reply (`costOf`: the longest
configured value of the code in any table, or its Host Requirements
default, plus its code and length octets), and checks that with the
control options and the longest client identifier it fits 548 octets.
`sizes_spec` reads the check back. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerParams DhcpServerHostReq

namespace DhcpServerBudget

/-- The longest value of `code` in a table, as one more than its length
(0 when the table has none), from `best`. -/
def longestOf {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat) (best : Nat) : Nat :=
  l.foldl (fun b r => if cd r = code then max b (ln r + 1) else b) best

theorem longer_spec (a b : Usize) : server.budget.longer a b = ok (if a.val > b.val then a else b) := by
  unfold server.budget.longer
  by_cases h : a > b
  · have h' : a.val > b.val := h
    simp [h, h']
  · have h' : ¬ a.val > b.val := h
    simp [h, h']

theorem longestOf_le {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat) (best : Nat)
    (hl : ∀ r ∈ l, ln r ≤ 255) (hb : best ≤ 256) : longestOf l code cd ln best ≤ 256 := by
  induction l generalizing best with
  | nil => simpa [longestOf] using hb
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    apply ih _ (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    split
    · have := hl a List.mem_cons_self; omega
    · exact hb

theorem longestOf_ge_best {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat)
    (best : Nat) : best ≤ longestOf l code cd ln best := by
  induction l generalizing best with
  | nil => simp [longestOf]
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    refine le_trans ?_ (ih _)
    split <;> omega

theorem longestOf_ge {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat)
    (best : Nat) (r : α) (hr : r ∈ l) (hc : cd r = code) : ln r + 1 ≤ longestOf l code cd ln best := by
  induction l generalizing best with
  | nil => cases hr
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [ite_t _ _ hc]
      exact le_trans (by omega) (longestOf_ge_best l code cd ln _)
    · exact ih _ hr

theorem explicit_longest_loop_spec (s : Slice server.config.Param) (code : U8)
    (hl : ∀ r ∈ s.val, r.value.length.val ≤ 255) :
    ∀ n (i best : Usize), s.val.length - i.val = n → i.val ≤ s.val.length → best.val ≤ 256 →
      ∃ x, server.budget.explicit_longest_loop s code best i = ok x ∧
        x.val = longestOf (s.val.drop i.val) code (·.code) (·.value.length.val) best.val := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i best hn hle hb
    rw [server.budget.explicit_longest_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨best, rfl, rfl⟩
  | succ n ih =>
    intro i best hn hle hb
    have hi : i.val < s.val.length := by omega
    rw [server.budget.explicit_longest_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi]
    simp only [longestOf, List.foldl_cons]
    have hrow := hl _ (List.getElem_mem hi)
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec
        (x := s.val[i.val].value.length) (y := 1#usize) (by simp; omega))
      have hjv' : j.val = s.val[i.val].value.length.val + 1 := by rw [hjv]; simp
      simp only [hc, ↓reduceIte, hj, bind_ok, longer_spec]
      rw [hi2, bind_ok]
      have hb' : (if best.val > j.val then best else j).val ≤ 256 := by split <;> omega
      obtain ⟨x, hx, hxv⟩ := ih i2 _ (by omega) (by omega) hb'
      refine ⟨x, hx, ?_⟩
      rw [hxv, hi2v]
      congr 1
      split <;> omega
    · simp only [hc, ↓reduceIte, bind_ok]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 best (by omega) (by omega) hb
      exact ⟨x, hx, by rw [hxv, hi2v]; rfl⟩

theorem clients_longest_loop_spec (s : Slice server.config.ClientParam) (code : U8)
    (hl : ∀ r ∈ s.val, r.value.length.val ≤ 255) :
    ∀ n (i best : Usize), s.val.length - i.val = n → i.val ≤ s.val.length → best.val ≤ 256 →
      ∃ x, server.budget.clients_longest_loop s code best i = ok x ∧
        x.val = longestOf (s.val.drop i.val) code (·.code) (·.value.length.val) best.val := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i best hn hle hb
    rw [server.budget.clients_longest_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨best, rfl, rfl⟩
  | succ n ih =>
    intro i best hn hle hb
    have hi : i.val < s.val.length := by omega
    rw [server.budget.clients_longest_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi]
    simp only [longestOf, List.foldl_cons]
    have hrow := hl _ (List.getElem_mem hi)
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec
        (x := s.val[i.val].value.length) (y := 1#usize) (by simp; omega))
      have hjv' : j.val = s.val[i.val].value.length.val + 1 := by rw [hjv]; simp
      simp only [hc, ↓reduceIte, hj, bind_ok, longer_spec]
      rw [hi2, bind_ok]
      have hb' : (if best.val > j.val then best else j).val ≤ 256 := by split <;> omega
      obtain ⟨x, hx, hxv⟩ := ih i2 _ (by omega) (by omega) hb'
      refine ⟨x, hx, ?_⟩
      rw [hxv, hi2v]
      congr 1
      split <;> omega
    · simp only [hc, ↓reduceIte, bind_ok]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 best (by omega) (by omega) hb
      exact ⟨x, hx, by rw [hxv, hi2v]; rfl⟩

theorem classes_longest_loop_spec (s : Slice server.config.ClassParam) (code : U8)
    (hl : ∀ r ∈ s.val, r.value.length.val ≤ 255) :
    ∀ n (i best : Usize), s.val.length - i.val = n → i.val ≤ s.val.length → best.val ≤ 256 →
      ∃ x, server.budget.classes_longest_loop s code best i = ok x ∧
        x.val = longestOf (s.val.drop i.val) code (·.code) (·.value.length.val) best.val := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i best hn hle hb
    rw [server.budget.classes_longest_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨best, rfl, rfl⟩
  | succ n ih =>
    intro i best hn hle hb
    have hi : i.val < s.val.length := by omega
    rw [server.budget.classes_longest_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi]
    simp only [longestOf, List.foldl_cons]
    have hrow := hl _ (List.getElem_mem hi)
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec
        (x := s.val[i.val].value.length) (y := 1#usize) (by simp; omega))
      have hjv' : j.val = s.val[i.val].value.length.val + 1 := by rw [hjv]; simp
      simp only [hc, ↓reduceIte, hj, bind_ok, longer_spec]
      rw [hi2, bind_ok]
      have hb' : (if best.val > j.val then best else j).val ≤ 256 := by split <;> omega
      obtain ⟨x, hx, hxv⟩ := ih i2 _ (by omega) (by omega) hb'
      refine ⟨x, hx, ?_⟩
      rw [hxv, hi2v]
      congr 1
      split <;> omega
    · simp only [hc, ↓reduceIte, bind_ok]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 best (by omega) (by omega) hb
      exact ⟨x, hx, by rw [hxv, hi2v]; rfl⟩

theorem subnets_longest_loop_spec (s : Slice server.config.SubnetParam) (code : U8)
    (hl : ∀ r ∈ s.val, r.value.length.val ≤ 255) :
    ∀ n (i best : Usize), s.val.length - i.val = n → i.val ≤ s.val.length → best.val ≤ 256 →
      ∃ x, server.budget.subnets_longest_loop s code best i = ok x ∧
        x.val = longestOf (s.val.drop i.val) code (·.code) (·.value.length.val) best.val := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i best hn hle hb
    rw [server.budget.subnets_longest_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨best, rfl, rfl⟩
  | succ n ih =>
    intro i best hn hle hb
    have hi : i.val < s.val.length := by omega
    rw [server.budget.subnets_longest_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi]
    simp only [longestOf, List.foldl_cons]
    have hrow := hl _ (List.getElem_mem hi)
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec
        (x := s.val[i.val].value.length) (y := 1#usize) (by simp; omega))
      have hjv' : j.val = s.val[i.val].value.length.val + 1 := by rw [hjv]; simp
      simp only [hc, ↓reduceIte, hj, bind_ok, longer_spec]
      rw [hi2, bind_ok]
      have hb' : (if best.val > j.val then best else j).val ≤ 256 := by split <;> omega
      obtain ⟨x, hx, hxv⟩ := ih i2 _ (by omega) (by omega) hb'
      refine ⟨x, hx, ?_⟩
      rw [hxv, hi2v]
      congr 1
      split <;> omega
    · simp only [hc, ↓reduceIte, bind_ok]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 best (by omega) (by omega) hb
      exact ⟨x, hx, by rw [hxv, hi2v]; rfl⟩


/-- The length of the Host Requirements default of a code other than 28,
as one more than its length (0 when there is none). -/
def hrLongest (c : server.config.Config) (code : U8) : Nat :=
  ((DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val).map
    (fun v => v.bytes.length + 1)).getD 0

/-- `default_longest`. -/
def defLongest (c : server.config.Config) (code : U8) : Nat :=
  if codesHas c.recognized (oct code) then
    (if code = 28#u8 then 5 else hrLongest c code)
  else 0

theorem default_longest_spec (c : server.config.Config) (hc : CfgOk c) (code : U8) :
    ∃ x, server.budget.default_longest c code = ok x ∧ x.val = defLongest c code := by
  unfold server.budget.default_longest defLongest
  rw [codes_has_spec, bind_ok]
  cases codesHas c.recognized (oct code)
  · exact ⟨_, rfl, rfl⟩
  simp only [↓reduceIte]
  by_cases h28 : code = 28#u8
  · simp only [h28, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  · simp only [h28, ↓reduceIte]
    obtain ⟨len, a, hl, hl4, hlv⟩ := host_req_bytes_spec c.host hc.keepalive code
    rw [hl, bind_ok₂]
    unfold hrLongest
    by_cases h0 : len = 0#usize
    · have h0' : len.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte]
      rw [h0'] at hlv
      simp only [↓reduceIte] at hlv
      have hn : DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val = none := by
        cases hh : DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val <;> simp_all
      rw [hn]
      exact ⟨_, rfl, rfl⟩
    · have h0' : len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp only [h0, ↓reduceIte]
      rw [ite_f _ _ h0'] at hlv
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := len) (y := 1#usize) (by
        have := DhcpEncode.usize_max_ge_2_32; simp; omega))
      have ha : a.val.length = 4 := by simp
      cases hh : DhcpHostDefaults.hostRequirement (ctxOf c.host) code.val with
      | none => rw [hh] at hlv; simp at hlv
      | some v =>
        rw [hh] at hlv
        simp only [Option.map_some, Option.some.injEq] at hlv
        refine ⟨x, hx, ?_⟩
        rw [hxv, Option.map_some, Option.getD_some, ← hlv]
        simp [octs, List.length_take, ha]
        omega

/-- `code_cost`. -/
def costOf (c : server.config.Config) (code : U8) : Nat :=
  let best := max (max (max (max
    (longestOf c.explicit.val code (·.code) (·.value.length.val) 0)
    (longestOf c.clients.val code (·.code) (·.value.length.val) 0))
    (longestOf c.classes.val code (·.code) (·.value.length.val) 0))
    (longestOf c.subnets.val code (·.code) (·.value.length.val) 0))
    (defLongest c code)
  if best = 0 then 0 else best + 1

theorem hrLongest_le (c : server.config.Config) (code : U8) : hrLongest c code ≤ 5 := by
  unfold hrLongest DhcpHostDefaults.hostRequirement
  split <;> simp [DhcpHostDefaults.Value.bytes, DhcpHostDefaults.wordBytes]

theorem defLongest_le (c : server.config.Config) (code : U8) : defLongest c code ≤ 5 := by
  unfold defLongest
  have := hrLongest_le c code
  split
  · split <;> omega
  · omega

theorem costOf_le (c : server.config.Config) (hc : CfgOk c) (code : U8) : costOf c code ≤ 257 := by
  unfold costOf
  have h1 := longestOf_le c.explicit.val code (·.code) (·.value.length.val) 0
    (fun r hr => (hc.explicit r hr).len) (by omega)
  have h2 := longestOf_le c.clients.val code (·.code) (·.value.length.val) 0
    (fun r hr => (hc.clients r hr).2.2.len) (by omega)
  have h3 := longestOf_le c.classes.val code (·.code) (·.value.length.val) 0
    (fun r hr => (hc.classes r hr).2.len) (by omega)
  have h4 := longestOf_le c.subnets.val code (·.code) (·.value.length.val) 0
    (fun r hr => (hc.subnets r hr).2.len) (by omega)
  have h5 := defLongest_le c code
  dsimp only
  split <;> omega

theorem code_cost_spec (c : server.config.Config) (hc : CfgOk c) (code : U8) :
    ∃ x, server.budget.code_cost c code = ok x ∧ x.val = costOf c code := by
  unfold server.budget.code_cost server.budget.explicit_longest server.budget.clients_longest
    server.budget.classes_longest server.budget.subnets_longest
  obtain ⟨e, he, hev⟩ := explicit_longest_loop_spec c.explicit code
    (fun r hr => (hc.explicit r hr).len) _ 0#usize 0#usize rfl (by simp) (by simp)
  obtain ⟨cl, hcl, hclv⟩ := clients_longest_loop_spec c.clients code
    (fun r hr => (hc.clients r hr).2.2.len) _ 0#usize 0#usize rfl (by simp) (by simp)
  obtain ⟨cs, hcs, hcsv⟩ := classes_longest_loop_spec c.classes code
    (fun r hr => (hc.classes r hr).2.len) _ 0#usize 0#usize rfl (by simp) (by simp)
  obtain ⟨sn, hsn, hsnv⟩ := subnets_longest_loop_spec c.subnets code
    (fun r hr => (hc.subnets r hr).2.len) _ 0#usize 0#usize rfl (by simp) (by simp)
  obtain ⟨d, hd, hdv⟩ := default_longest_spec c hc code
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hev hclv hcsv hsnv
  rw [he, bind_ok, hcl, bind_ok, longer_spec, bind_ok, hcs, bind_ok, longer_spec, bind_ok,
    hsn, bind_ok, longer_spec, bind_ok, hd, bind_ok, longer_spec, bind_ok]
  have hmax : ∀ a b : Usize, (if a.val > b.val then a else b).val = max a.val b.val := by
    intro a b; split <;> omega
  set best := (if (if (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs).val > sn.val then
      (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs) else sn).val > d.val then
      (if (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs).val > sn.val then
      (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs) else sn) else d) with hbest
  have hbv : best.val = max (max (max (max e.val cl.val) cs.val) sn.val) d.val := by
    rw [hbest, hmax, hmax, hmax, hmax]
  have hb258 : best.val ≤ 256 := by
    rw [hbv]
    have h1 : e.val ≤ 256 := by
      rw [hev]; exact longestOf_le _ _ _ _ 0 (fun r hr => (hc.explicit r hr).len) (by omega)
    have h2 : cl.val ≤ 256 := by
      rw [hclv]; exact longestOf_le _ _ _ _ 0 (fun r hr => (hc.clients r hr).2.2.len) (by omega)
    have h3 : cs.val ≤ 256 := by
      rw [hcsv]; exact longestOf_le _ _ _ _ 0 (fun r hr => (hc.classes r hr).2.len) (by omega)
    have h4 : sn.val ≤ 256 := by
      rw [hsnv]; exact longestOf_le _ _ _ _ 0 (fun r hr => (hc.subnets r hr).2.len) (by omega)
    have h5 : d.val ≤ 5 := by rw [hdv]; exact defLongest_le c code
    omega
  unfold costOf
  rw [← hev, ← hclv, ← hcsv, ← hsnv, ← hdv, ← hbv]
  by_cases h0 : best = 0#usize
  · simp only [h0, ↓reduceIte]
    exact ⟨_, rfl, by simp⟩
  · have h0' : best.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp only [h0, ↓reduceIte, h0']
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := best) (y := 1#usize) (by
      have := DhcpEncode.usize_max_ge_2_32; simp; omega))
    exact ⟨x, hx, by rw [hxv]; simp⟩

/-- The costs of the codes from `lo` to 254. -/
def sumCost (c : server.config.Config) (lo : Nat) : Nat :=
  ((List.range' lo (255 - lo)).map (fun n => costOf c (u8of n))).sum

theorem sumCost_step (c : server.config.Config) (lo : Nat) (h : lo < 255) :
    sumCost c lo = costOf c (u8of lo) + sumCost c (lo + 1) := by
  unfold sumCost
  have : 255 - lo = (255 - (lo + 1)) + 1 := by omega
  rw [this, List.range'_succ, List.map_cons, List.sum_cons]

theorem sumCost_end (c : server.config.Config) : sumCost c 255 = 0 := by
  simp [sumCost]

theorem cast_usize_u8of (code : Usize) : UScalar.cast .U8 code = u8of code.val :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, u8of_val]; simp)

theorem sizes_loop_spec (c : server.config.Config) (hc : CfgOk c) :
    ∀ n (code total : Usize), 255 - code.val = n → code.val ≤ 255 →
      total.val + 258 * (255 - code.val) ≤ 2 ^ 32 - 1 →
      ∃ x, server.budget.sizes_fit_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max total code = ok x ∧ x.val = total.val + sumCost c code.val := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro code total hn hle htot
    have h255 : code.val = 255 := by omega
    rw [server.budget.sizes_fit_loop]
    have hlt : ¬ (code < 255#usize) := by change ¬ (code.val < (255#usize).val); simp; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨total, rfl, ?_⟩
    rw [h255, sumCost_end]; rfl
  | succ n ih =>
    intro code total hn hle htot
    have hlt' : code.val < 255 := by omega
    rw [server.budget.sizes_fit_loop]
    have hlt : code < 255#usize := by change code.val < (255#usize).val; simp; omega
    simp only [hlt, ↓reduceIte, lift, bind_ok, cast_usize_u8of]
    obtain ⟨cc, hcc, hccv⟩ := code_cost_spec { c with } hc (u8of code.val)
    rw [hcc, bind_ok]
    have hcl : cc.val ≤ 258 := by rw [hccv]; have := costOf_le c hc (u8of code.val); omega
    obtain ⟨t1, ht1, ht1v⟩ := Library.ok_of_spec (Usize.add_spec (x := total) (y := cc) (by omega))
    rw [ht1, bind_ok]
    obtain ⟨c1, hc1, hc1v⟩ := Library.ok_of_spec (Usize.add_spec (x := code) (y := 1#usize)
      (by simp; omega))
    rw [hc1, bind_ok]
    have hc1' : c1.val = code.val + 1 := by rw [hc1v]; simp
    obtain ⟨x, hx, hxv⟩ := ih c1 t1 (by omega) (by omega) (by rw [ht1v, hc1']; omega)
    refine ⟨x, hx, ?_⟩
    rw [hxv, ht1v, hc1', sumCost_step c code.val hlt', hccv]
    have : costOf { c with } (u8of code.val) = costOf c (u8of code.val) := rfl
    rw [this]; omega

theorem control_bytes : server.budget.CONTROL_BYTES = ok 273#usize := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  unfold server.budget.CONTROL_BYTES
  obtain ⟨a1, h1, v1⟩ := Library.ok_of_spec (Usize.add_spec (x := 240#usize) (y := 3#usize) (by simp; omega))
  rw [h1, bind_ok]
  obtain ⟨a2, h2, v2⟩ := Library.ok_of_spec (Usize.add_spec (x := a1) (y := 6#usize) (by simp at v1 ⊢; omega))
  rw [h2, bind_ok]
  obtain ⟨a3, h3, v3⟩ := Library.ok_of_spec (Usize.add_spec (x := a2) (y := 6#usize) (by simp at v1 v2 ⊢; omega))
  rw [h3, bind_ok]
  obtain ⟨a4, h4, v4⟩ := Library.ok_of_spec (Usize.add_spec (x := a3) (y := 6#usize) (by simp at v1 v2 v3 ⊢; omega))
  rw [h4, bind_ok]
  obtain ⟨a5, h5, v5⟩ := Library.ok_of_spec (Usize.add_spec (x := a4) (y := 6#usize) (by simp at v1 v2 v3 v4 ⊢; omega))
  rw [h5, bind_ok]
  obtain ⟨a6, h6, v6⟩ := Library.ok_of_spec (Usize.add_spec (x := a5) (y := 5#usize) (by simp at v1 v2 v3 v4 v5 ⊢; omega))
  rw [h6, bind_ok]
  obtain ⟨a7, h7, v7⟩ := Library.ok_of_spec (Usize.add_spec (x := a6) (y := 1#usize) (by simp at v1 v2 v3 v4 v5 v6 ⊢; omega))
  rw [h7]
  congr 1
  apply UScalar.eq_of_val_eq
  simp at v1 v2 v3 v4 v5 v6 v7 ⊢
  omega

/-- `sizes_fit`: the worst case fits 548 octets. -/
theorem sizes_spec (c : server.config.Config) (hc : CfgOk c)
    (h : server.budget.sizes_fit c = ok true) :
    275 + c.client_id_bytes_max.val + sumCost c 1 ≤ 548 := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  have hid := hc.idmax
  unfold server.budget.sizes_fit at h
  rw [control_bytes, bind_ok] at h
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := 273#usize) (y := 2#usize)
    (by simp; omega))
  rw [hi1, bind_ok] at h
  have hi1' : i1.val = 275 := by rw [hi1v]; simp
  obtain ⟨t, ht, htv⟩ := Library.ok_of_spec (Usize.add_spec (x := i1) (y := c.client_id_bytes_max)
    (by omega))
  rw [ht, bind_ok] at h
  obtain ⟨x, hx, hxv⟩ := sizes_loop_spec c hc _ 1#usize t rfl (by simp) (by
    rw [htv, hi1']; simp; omega)
  rw [hx, bind_ok, Result.ok.injEq] at h
  have hle : x.val ≤ server.budget.REPLY_BYTES_MAX.val := of_decide_eq_true h
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := by simp [server.budget.REPLY_BYTES_MAX]
  rw [hR, hxv, htv, hi1'] at hle
  simpa using hle

end DhcpServerBudget
