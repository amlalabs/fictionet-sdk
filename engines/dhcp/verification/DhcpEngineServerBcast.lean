import DhcpEngineServerFit

/-! # What `budget`'s broadcast checks establish (`engines/dhcp/src/server/budget.rs`)

`configured_broadcasts_legal` and `default_broadcasts_legal` test every
broadcast address the configuration can put in a reply (option 28: every
configured value, and each pool's subnet broadcast when the server
recognizes the code) against every subnet mask it can put beside it
(option 1: every configured value), with `legal_broadcast` (RFC 2132
section 5.3, RFC 1122 section 3.2.1.3). `nth_span` reads the configured
values of a code across the tables in order (`allSpans`); `count_all`
counts them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerParams DhcpServerHostReq DhcpServerBudget

namespace DhcpServerBcast

/-- The configured values of `code` across the tables, in table order. -/
def allSpans (c : server.config.Config) (code : U8) : List server.config.Span :=
  (c.explicit.val.filter (fun r => r.code == code)).map (·.value) ++
  ((c.clients.val.filter (fun r => r.code == code)).map (·.value) ++
  ((c.classes.val.filter (fun r => r.code == code)).map (·.value) ++
  (c.subnets.val.filter (fun r => r.code == code)).map (·.value)))

theorem count_explicit_spec (s : Slice server.config.Param) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_explicit_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_explicit_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_explicit_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem count_clients_spec (s : Slice server.config.ClientParam) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_clients_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_clients_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_clients_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem count_classes_spec (s : Slice server.config.ClassParam) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_classes_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_classes_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_classes_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem count_subnets_spec (s : Slice server.config.SubnetParam) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_subnets_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    rw [server.budget.count_subnets_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_subnets_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Usize.add_spec (x := acc) (y := 1#usize)
        (by simp; omega))
      have ha1' : a1.val = acc.val + 1 := by rw [ha1v]; simp
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1', hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

theorem nth_explicit_spec (c : server.config.Config) (code : U8) :
    ∀ n (k j : Usize), c.explicit.val.length - j.val = n → j.val ≤ c.explicit.val.length →
      (∀ r, ((c.explicit.val.drop j.val).filter (fun r => r.code == code))[k.val]? = some r →
        server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j = ok r.value) ∧
      (((c.explicit.val.drop j.val).filter (fun r => r.code == code)).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - ((c.explicit.val.drop j.val).filter
            (fun r => r.code == code)).length ∧
          server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j = server.budget.nth_client_span { c with } code k') := by
  intro n
  induction n with
  | zero =>
    intro k j hn hle
    have hd : c.explicit.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    refine ⟨fun r hr => by simp at hr, fun _ => ⟨k, by simp, ?_⟩⟩
    rw [server.budget.nth_span_loop]
    simp only [not_lt_len j c.explicit (by omega), ↓reduceIte]
  | succ n ih =>
    intro k j hn hle
    have hj : j.val < c.explicit.val.length := by omega
    obtain ⟨j1, hj1, hj1v⟩ := succ_ok j c.explicit.val.length hj (slice_max c.explicit)
    have e1 : c.explicit.val.length - j1.val = n := by rw [hj1v]; omega
    have e2 : j1.val ≤ c.explicit.val.length := by rw [hj1v]; omega
    have ih' := ih k j1 e1 e2
    rw [hj1v] at ih'
    rw [List.drop_eq_getElem_cons hj, List.filter_cons]
    by_cases hc : c.explicit.val[j.val].code = code
    · simp only [hc, beq_self_eq_true, ↓reduceIte, List.length_cons]
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        refine ⟨fun r hr => ?_, fun h => by omega⟩
        rw [hk0] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        rw [server.budget.nth_span_loop]
        simp only [lt_len j c.explicit hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        have ih1 := ih k1 j1 e1 e2
        rw [hj1v, hk1'] at ih1
        have hrun : server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j =
            server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k1 j1 := by
          rw [server.budget.nth_span_loop]
          simp only [lt_len j c.explicit hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk,
            hk1, hj1]
        rw [hrun]
        refine ⟨fun r hr => ?_, fun h => ?_⟩
        · apply ih1.1
          rw [List.getElem?_cons] at hr
          simp only [hk0, ↓reduceIte] at hr
          exact hr
        · obtain ⟨k', hk', hrun'⟩ := ih1.2 (by omega)
          exact ⟨k', by omega, hrun'⟩
    · have hf : (c.explicit.val[j.val].code == code) = false := by simpa using hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hrun : server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j =
          server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j1 := by
        rw [server.budget.nth_span_loop]
        simp only [lt_len j c.explicit hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hj1]
      rw [hrun]
      exact ih'

theorem nth_clients_spec (c : server.config.Config) (code : U8) :
    ∀ n (k j : Usize), c.clients.val.length - j.val = n → j.val ≤ c.clients.val.length →
      (∀ r, ((c.clients.val.drop j.val).filter (fun r => r.code == code))[k.val]? = some r →
        server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j = ok r.value) ∧
      (((c.clients.val.drop j.val).filter (fun r => r.code == code)).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - ((c.clients.val.drop j.val).filter
            (fun r => r.code == code)).length ∧
          server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j = server.budget.nth_class_span { c with } code k') := by
  intro n
  induction n with
  | zero =>
    intro k j hn hle
    have hd : c.clients.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    refine ⟨fun r hr => by simp at hr, fun _ => ⟨k, by simp, ?_⟩⟩
    rw [server.budget.nth_client_span_loop]
    simp only [not_lt_len j c.clients (by omega), ↓reduceIte]
  | succ n ih =>
    intro k j hn hle
    have hj : j.val < c.clients.val.length := by omega
    obtain ⟨j1, hj1, hj1v⟩ := succ_ok j c.clients.val.length hj (slice_max c.clients)
    have e1 : c.clients.val.length - j1.val = n := by rw [hj1v]; omega
    have e2 : j1.val ≤ c.clients.val.length := by rw [hj1v]; omega
    have ih' := ih k j1 e1 e2
    rw [hj1v] at ih'
    rw [List.drop_eq_getElem_cons hj, List.filter_cons]
    by_cases hc : c.clients.val[j.val].code = code
    · simp only [hc, beq_self_eq_true, ↓reduceIte, List.length_cons]
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        refine ⟨fun r hr => ?_, fun h => by omega⟩
        rw [hk0] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        rw [server.budget.nth_client_span_loop]
        simp only [lt_len j c.clients hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        have ih1 := ih k1 j1 e1 e2
        rw [hj1v, hk1'] at ih1
        have hrun : server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j =
            server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k1 j1 := by
          rw [server.budget.nth_client_span_loop]
          simp only [lt_len j c.clients hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk,
            hk1, hj1]
        rw [hrun]
        refine ⟨fun r hr => ?_, fun h => ?_⟩
        · apply ih1.1
          rw [List.getElem?_cons] at hr
          simp only [hk0, ↓reduceIte] at hr
          exact hr
        · obtain ⟨k', hk', hrun'⟩ := ih1.2 (by omega)
          exact ⟨k', by omega, hrun'⟩
    · have hf : (c.clients.val[j.val].code == code) = false := by simpa using hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hrun : server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j =
          server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j1 := by
        rw [server.budget.nth_client_span_loop]
        simp only [lt_len j c.clients hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hj1]
      rw [hrun]
      exact ih'

theorem nth_classes_spec (c : server.config.Config) (code : U8) :
    ∀ n (k j : Usize), c.classes.val.length - j.val = n → j.val ≤ c.classes.val.length →
      (∀ r, ((c.classes.val.drop j.val).filter (fun r => r.code == code))[k.val]? = some r →
        server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j = ok r.value) ∧
      (((c.classes.val.drop j.val).filter (fun r => r.code == code)).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - ((c.classes.val.drop j.val).filter
            (fun r => r.code == code)).length ∧
          server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j = server.budget.nth_subnet_span { c with } code k') := by
  intro n
  induction n with
  | zero =>
    intro k j hn hle
    have hd : c.classes.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    refine ⟨fun r hr => by simp at hr, fun _ => ⟨k, by simp, ?_⟩⟩
    rw [server.budget.nth_class_span_loop]
    simp only [not_lt_len j c.classes (by omega), ↓reduceIte]
  | succ n ih =>
    intro k j hn hle
    have hj : j.val < c.classes.val.length := by omega
    obtain ⟨j1, hj1, hj1v⟩ := succ_ok j c.classes.val.length hj (slice_max c.classes)
    have e1 : c.classes.val.length - j1.val = n := by rw [hj1v]; omega
    have e2 : j1.val ≤ c.classes.val.length := by rw [hj1v]; omega
    have ih' := ih k j1 e1 e2
    rw [hj1v] at ih'
    rw [List.drop_eq_getElem_cons hj, List.filter_cons]
    by_cases hc : c.classes.val[j.val].code = code
    · simp only [hc, beq_self_eq_true, ↓reduceIte, List.length_cons]
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        refine ⟨fun r hr => ?_, fun h => by omega⟩
        rw [hk0] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        rw [server.budget.nth_class_span_loop]
        simp only [lt_len j c.classes hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        have ih1 := ih k1 j1 e1 e2
        rw [hj1v, hk1'] at ih1
        have hrun : server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j =
            server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
            c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
            c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
            c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k1 j1 := by
          rw [server.budget.nth_class_span_loop]
          simp only [lt_len j c.classes hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hk,
            hk1, hj1]
        rw [hrun]
        refine ⟨fun r hr => ?_, fun h => ?_⟩
        · apply ih1.1
          rw [List.getElem?_cons] at hr
          simp only [hk0, ↓reduceIte] at hr
          exact hr
        · obtain ⟨k', hk', hrun'⟩ := ih1.2 (by omega)
          exact ⟨k', by omega, hrun'⟩
    · have hf : (c.classes.val[j.val].code == code) = false := by simpa using hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hrun : server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j =
          server.budget.nth_class_span_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max code k j1 := by
        rw [server.budget.nth_class_span_loop]
        simp only [lt_len j c.classes hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok, hc, hj1]
      rw [hrun]
      exact ih'

theorem nth_subnets_spec (s : Slice server.config.SubnetParam) (code : U8) :
    ∀ n (k j : Usize), s.val.length - j.val = n → j.val ≤ s.val.length →
      ∀ r, ((s.val.drop j.val).filter (fun r => r.code == code))[k.val]? = some r →
        server.budget.nth_subnet_span_loop s code k j = ok r.value := by
  intro n
  induction n with
  | zero =>
    intro k j hn hle r hr
    rw [List.drop_eq_nil_of_le (by omega)] at hr
    simp at hr
  | succ n ih =>
    intro k j hn hle r hr
    have hj : j.val < s.val.length := by omega
    obtain ⟨j1, hj1, hj1v⟩ := succ_ok j s.val.length hj (slice_max s)
    have e1 : s.val.length - j1.val = n := by rw [hj1v]; omega
    have e2 : j1.val ≤ s.val.length := by rw [hj1v]; omega
    rw [List.drop_eq_getElem_cons hj, List.filter_cons] at hr
    rw [server.budget.nth_subnet_span_loop]
    simp only [lt_len j s hj, ↓reduceIte, DhcpEncode.slice_idx _ j hj, bind_ok]
    by_cases hc : s.val[j.val].code = code
    · simp only [hc, beq_self_eq_true, ↓reduceIte] at hr ⊢
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        rw [hk0] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        simp [hk]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        simp only [hk, ↓reduceIte, hk1, hj1, bind_ok]
        apply ih k1 j1 e1 e2
        rw [hj1v, hk1']
        rw [List.getElem?_cons] at hr
        simp only [hk0, ↓reduceIte] at hr
        exact hr
    · have hf : (s.val[j.val].code == code) = false := by simpa using hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hr
      simp only [hc, ↓reduceIte, hj1, bind_ok]
      apply ih k j1 e1 e2
      rw [hj1v]; exact hr

/-- `nth_span`: the `i`th configured value of a code. -/
theorem nth_span_spec (c : server.config.Config) (code : U8) (i : Usize)
    (hi : i.val < (allSpans c code).length) :
    server.budget.nth_span c code i = ok ((allSpans c code)[i.val]'hi) := by
  have hget : ∀ x, (allSpans c code)[i.val]? = some x → server.budget.nth_span c code i = ok x := by
    intro x hx
    unfold server.budget.nth_span
    have hE := nth_explicit_spec c code _ i 0#usize rfl (by simp)
    simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hE
    unfold allSpans at hx
    by_cases h1 : i.val < (c.explicit.val.filter (fun r => r.code == code)).length
    · rw [List.getElem?_append_left (by simpa using h1), List.getElem?_map] at hx
      cases hr : (c.explicit.val.filter (fun r => r.code == code))[i.val]? with
      | none => rw [hr] at hx; simp at hx
      | some r =>
        rw [hr] at hx; simp only [Option.map_some, Option.some.injEq] at hx
        rw [hE.1 r hr, hx]
    · obtain ⟨k1, hk1, hrun1⟩ := hE.2 (by omega)
      rw [hrun1]
      rw [List.getElem?_append_right (by simp; omega), List.length_map] at hx
      unfold server.budget.nth_client_span
      have hC := nth_clients_spec { c with } code _ k1 0#usize rfl (by simp)
      simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hC
      by_cases h2 : k1.val < (c.clients.val.filter (fun r => r.code == code)).length
      · rw [List.getElem?_append_left (by rw [List.length_map, ← hk1]; exact h2),
          List.getElem?_map, ← hk1] at hx
        cases hr : (c.clients.val.filter (fun r => r.code == code))[k1.val]? with
        | none => rw [hr] at hx; simp at hx
        | some r =>
          rw [hr] at hx; simp only [Option.map_some, Option.some.injEq] at hx
          rw [hC.1 r hr, hx]
      · obtain ⟨k2, hk2, hrun2⟩ := hC.2 (by omega)
        rw [hrun2]
        rw [List.getElem?_append_right (by rw [List.length_map, ← hk1]; exact Nat.le_of_not_lt h2),
          List.length_map] at hx
        unfold server.budget.nth_class_span
        have hK := nth_classes_spec { { c with } with } code _ k2 0#usize rfl (by simp)
        simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hK
        by_cases h3 : k2.val < (c.classes.val.filter (fun r => r.code == code)).length
        · rw [List.getElem?_append_left (by rw [List.length_map, ← hk1, ← hk2]; exact h3),
            List.getElem?_map, ← hk1, ← hk2] at hx
          cases hr : (c.classes.val.filter (fun r => r.code == code))[k2.val]? with
          | none => rw [hr] at hx; simp at hx
          | some r =>
            rw [hr] at hx; simp only [Option.map_some, Option.some.injEq] at hx
            rw [hK.1 r hr, hx]
        · obtain ⟨k3, hk3, hrun3⟩ := hK.2 (by omega)
          rw [hrun3]
          rw [List.getElem?_append_right (by rw [List.length_map, ← hk1, ← hk2]; exact Nat.le_of_not_lt h3),
            List.length_map, List.getElem?_map] at hx
          unfold server.budget.nth_subnet_span
          cases hr : (c.subnets.val.filter (fun r => r.code == code))[k3.val]? with
          | none =>
            have : (c.subnets.val.filter (fun r => r.code == code))[i.val -
                (c.explicit.val.filter (fun r => r.code == code)).length -
                (c.clients.val.filter (fun r => r.code == code)).length -
                (c.classes.val.filter (fun r => r.code == code)).length]? = none := by
              rw [← hr, hk3, hk2, hk1]
            rw [this] at hx; simp at hx
          | some r =>
            have : (c.subnets.val.filter (fun r => r.code == code))[i.val -
                (c.explicit.val.filter (fun r => r.code == code)).length -
                (c.clients.val.filter (fun r => r.code == code)).length -
                (c.classes.val.filter (fun r => r.code == code)).length]? = some r := by
              rw [← hr, hk3, hk2, hk1]
            rw [this] at hx; simp only [Option.map_some, Option.some.injEq] at hx
            have := nth_subnets_spec c.subnets code _ k3 0#usize rfl (by simp) r
              (by simpa using hr)
            rw [this, hx]
  exact hget _ (List.getElem?_eq_getElem hi)

/-- `count_all`: the number of configured values of a code. -/
theorem count_all_spec (c : server.config.Config) (code : U8) (x : Usize)
    (h : server.budget.count_all c code = ok x) : x.val = (allSpans c code).length := by
  unfold server.budget.count_all server.budget.count_explicit server.budget.count_clients
    server.budget.count_classes server.budget.count_subnets at h
  obtain ⟨e, he, hev⟩ := count_explicit_spec c.explicit code _ 0#usize 0#usize rfl (by simp)
    (by simp)
  obtain ⟨cl, hcl, hclv⟩ := count_clients_spec c.clients code _ 0#usize 0#usize rfl (by simp)
    (by simp)
  obtain ⟨cs, hcs, hcsv⟩ := count_classes_spec c.classes code _ 0#usize 0#usize rfl (by simp)
    (by simp)
  obtain ⟨sn, hsn, hsnv⟩ := count_subnets_spec c.subnets code _ 0#usize 0#usize rfl (by simp)
    (by simp)
  rw [he, bind_ok, hcl, bind_ok] at h
  obtain ⟨a, ha, h⟩ := DhcpEncode.bind_eq_ok h
  rw [hcs, bind_ok] at h
  obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
  rw [hsn, bind_ok] at h
  have hav := DhcpEncode.usize_add_of_ok ha
  have hbv := DhcpEncode.usize_add_of_ok hb
  have hxv := DhcpEncode.usize_add_of_ok h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] at hev hclv hcsv hsnv
  rw [hxv, hbv, hav, hev, hclv, hcsv, hsnv]
  simp [allSpans]
  omega


/-- Every configured value of a code lies in a table. -/
theorem allSpans_mem (c : server.config.Config) (code : U8) (sp : server.config.Span)
    (h : sp ∈ allSpans c code) :
    (∃ r ∈ c.explicit.val, r.code = code ∧ r.value = sp) ∨
    (∃ r ∈ c.clients.val, r.code = code ∧ r.value = sp) ∨
    (∃ r ∈ c.classes.val, r.code = code ∧ r.value = sp) ∨
    (∃ r ∈ c.subnets.val, r.code = code ∧ r.value = sp) := by
  simp only [allSpans, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at h
  rcases h with ⟨r, ⟨hr, hc⟩, rfl⟩ | ⟨r, ⟨hr, hc⟩, rfl⟩ | ⟨r, ⟨hr, hc⟩, rfl⟩ | ⟨r, ⟨hr, hc⟩, rfl⟩
  · exact Or.inl ⟨r, hr, hc, rfl⟩
  · exact Or.inr (Or.inl ⟨r, hr, hc, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, hc, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, hr, hc, rfl⟩))

theorem allSpans_ok (c : server.config.Config) (hc : CfgOk c) (code : U8) (sp : server.config.Span)
    (h : sp ∈ allSpans c code) : ParamOk c.values code sp := by
  rcases allSpans_mem c code sp h with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ |
    ⟨r, hr, rfl, rfl⟩
  · exact hc.explicit r hr
  · exact (hc.clients r hr).2.2
  · exact (hc.classes r hr).2
  · exact (hc.subnets r hr).2

/-- A configured address or mask is four octets. -/
theorem span4 (vals : Slice U8) (code : U8) (sp : server.config.Span) (h : ParamOk vals code sp)
    (hcode : code = 28#u8 ∨ code = 1#u8) : sp.length.val = 4 := by
  obtain ⟨s, hs, hsv⟩ := octets_spec vals sp h.inside
  have hv := h.valid s hs
  have hsl : s.val.length = sp.length.val := by
    rw [hsv]; have := h.inside; unfold SpanIn at this
    simp [spanList, List.length_take, List.length_drop]; omega
  rw [DhcpRfc.option_valid_rfc code s (by
    have := DhcpEncode.usize_max_ge_2_32; have := h.len; omega), Result.ok.injEq] at hv
  rcases hcode with rfl | rfl
  · have hk : Dhcp.kindOf { toBitVec := (28#u8 : U8).bv } = some .addr := rfl
    simp only [hk] at hv
    simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk] at hv
    by_contra hne
    have hl : s.val.length ≠ 4 := by omega
    simp [hl] at hv
  · have hk : Dhcp.kindOf { toBitVec := (1#u8 : U8).bv } = some .subnetMask := rfl
    simp only [hk] at hv
    simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk] at hv
    by_contra hne
    have hl : s.val.length ≠ 4 := by omega
    simp [hl] at hv

/-- `word` of a configured four-octet value. -/
theorem word_spec (vals : Slice U8) (sp : server.config.Span) (hin : SpanIn vals sp)
    (h4 : sp.length.val = 4) :
    ∃ s w, server.config.octets vals sp = ok s ∧ server.budget.word s = ok w ∧
      ip w = Dhcp.word32 (spanOf vals.val sp) 0 := by
  obtain ⟨s, hs, hsv⟩ := octets_spec vals sp hin
  have hsl : s.val.length = 4 := by
    rw [hsv]; unfold SpanIn at hin; simp [spanList, List.length_take, List.length_drop]; omega
  obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec s 0#usize (by simp; omega)
  refine ⟨s, w, hs, hw, ?_⟩
  have hwire : spanOf vals.val sp = DhcpDecode.wire s := by
    rw [DhcpDecode.wire, hsv]; rfl
  rw [hwire, DhcpDecode.word32_wire s 0 (by omega)]
  simp only [ip, hwv]
  rfl


/-- What `broadcast_legal` checks of `b`, against every configured mask. -/
def LegalB (c : server.config.Config) (b : Dhcp.IPv4) : Prop :=
  Dhcp.legalBroadcast none b = true ∧
  ∀ sp ∈ allSpans c 1#u8, Dhcp.legalBroadcast (some (Dhcp.word32 (spanOf c.values.val sp) 0)) b = true

theorem bl_loop (c : server.config.Config) (hc : CfgOk c) (b : U32) (n : Usize)
    (hn : n.val = (allSpans c 1#u8).length) :
    ∀ k (i : Usize) (ok1 : Bool), n.val - i.val = k → i.val ≤ n.val →
      ∀ res, server.budget.broadcast_legal_loop c.pools c.values c.explicit c.clients c.classes
          c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
          c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max b n ok1 i = ok res → res = true →
        ok1 = true ∧ ∀ j (hj : j < (allSpans c 1#u8).length), i.val ≤ j →
          Dhcp.legalBroadcast (some (Dhcp.word32 (spanOf c.values.val
            ((allSpans c 1#u8)[j]'hj)) 0)) (ip b) = true := by
  intro k
  induction k with
  | zero =>
    intro i ok1 hk hle res h hres
    rw [server.budget.broadcast_legal_loop] at h
    have hlt : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact ⟨hres, fun j hj hij => by omega⟩
  | succ k ih =>
    intro i ok1 hk hle res h hres
    have hi : i.val < n.val := by omega
    have hi' : i.val < (allSpans c 1#u8).length := by omega
    rw [server.budget.broadcast_legal_loop] at h
    have hlt : i < n := hi
    simp only [hlt, ↓reduceIte] at h
    have hsp : server.budget.nth_span { c with } 1#u8 i = ok ((allSpans c 1#u8)[i.val]'hi') :=
      nth_span_spec { c with } 1#u8 i hi'
    rw [hsp, bind_ok] at h
    have hmem : (allSpans c 1#u8)[i.val]'hi' ∈ allSpans c 1#u8 := List.getElem_mem hi'
    have hpo := allSpans_ok c hc _ _ hmem
    obtain ⟨sl, w, hsl, hw, hwv⟩ := word_spec c.values _ hpo.inside (span4 _ _ _ hpo (Or.inr rfl))
    rw [hsl, bind_ok, hw, bind_ok, DhcpOptionKind.legal_broadcast_spec, bind_ok] at h
    obtain ⟨i4, hi4, hi4v⟩ := succ_ok i n.val hi (by
      have := DhcpEncode.usize_max_ge_2_32; have := n.hBounds; scalar_tac)
    rw [hi4, bind_ok] at h
    have := ih i4 _ (by omega) (by omega) res h hres
    rw [hi4v] at this
    obtain ⟨hand, hrest⟩ := this
    simp only [Bool.and_eq_true] at hand
    refine ⟨hand.1, fun j hj hij => ?_⟩
    by_cases hji : j = i.val
    · subst hji
      have := hand.2
      simp only [Option.map_some] at this
      rw [← hwv]
      exact this
    · exact hrest j hj (by omega)

theorem broadcast_legal_spec (c : server.config.Config) (hc : CfgOk c) (b : U32)
    (h : server.budget.broadcast_legal c b = ok true) : LegalB c (ip b) := by
  unfold server.budget.broadcast_legal at h
  rw [DhcpOptionKind.legal_broadcast_spec, bind_ok] at h
  simp only [Option.map_none] at h
  by_cases h1 : Dhcp.legalBroadcast none (UInt32.ofNat b.val) = true
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨n, hn, h⟩ := DhcpEncode.bind_eq_ok h
    have hnv := count_all_spec c 1#u8 n hn
    obtain ⟨-, hall⟩ := bl_loop c hc b n hnv _ 0#usize true rfl (by simp) true h rfl
    refine ⟨h1, fun sp hsp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsp
    exact hall j hj (by simp)
  · simp [h1] at h

theorem cbl_loop (c : server.config.Config) (hc : CfgOk c) (n : Usize)
    (hn : n.val = (allSpans c 28#u8).length) :
    ∀ k (i : Usize) (ok1 : Bool), n.val - i.val = k → i.val ≤ n.val →
      ∀ res, server.budget.configured_broadcasts_legal_loop c.pools c.values c.explicit c.clients
          c.classes c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
          c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max n i ok1 = ok res → res = true →
        ok1 = true ∧ ∀ j (hj : j < (allSpans c 28#u8).length), i.val ≤ j →
          LegalB c (Dhcp.word32 (spanOf c.values.val ((allSpans c 28#u8)[j]'hj)) 0) := by
  intro k
  induction k with
  | zero =>
    intro i ok1 hk hle res h hres
    rw [server.budget.configured_broadcasts_legal_loop] at h
    have hlt : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact ⟨hres, fun j hj hij => by omega⟩
  | succ k ih =>
    intro i ok1 hk hle res h hres
    have hi : i.val < n.val := by omega
    have hi' : i.val < (allSpans c 28#u8).length := by omega
    rw [server.budget.configured_broadcasts_legal_loop] at h
    have hlt : i < n := hi
    simp only [hlt, ↓reduceIte] at h
    have hsp : server.budget.nth_span { c with } 28#u8 i = ok ((allSpans c 28#u8)[i.val]'hi') :=
      nth_span_spec { c with } 28#u8 i hi'
    rw [hsp, bind_ok] at h
    have hmem : (allSpans c 28#u8)[i.val]'hi' ∈ allSpans c 28#u8 := List.getElem_mem hi'
    have hpo := allSpans_ok c hc _ _ hmem
    obtain ⟨sl, w, hsl, hw, hwv⟩ := word_spec c.values _ hpo.inside (span4 _ _ _ hpo (Or.inl rfl))
    rw [hsl, bind_ok, hw, bind_ok] at h
    obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
    obtain ⟨i4, hi4, hi4v⟩ := succ_ok i n.val hi (by
      have := DhcpEncode.usize_max_ge_2_32; have := n.hBounds; scalar_tac)
    rw [hi4, bind_ok] at h
    have := ih i4 _ (by omega) (by omega) res h hres
    rw [hi4v] at this
    obtain ⟨hand, hrest⟩ := this
    simp only [Bool.and_eq_true] at hand
    refine ⟨hand.1, fun j hj hij => ?_⟩
    by_cases hji : j = i.val
    · subst hji
      rw [← hwv]
      rw [hand.2] at hb1
      exact broadcast_legal_spec { c with } hc w hb1
    · exact hrest j hj (by omega)

theorem dbl_loop (c : server.config.Config) (hc : CfgOk c) :
    ∀ k (i : Usize) (ok1 : Bool), c.pools.val.length - i.val = k → i.val ≤ c.pools.val.length →
      ∀ res, server.budget.default_broadcasts_legal_loop c.pools c.values c.explicit c.clients
          c.classes c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
          c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max i ok1 = ok res → res = true →
        ok1 = true ∧ ∀ j (hj : j < c.pools.val.length), i.val ≤ j →
          LegalB c (ip (c.pools.val[j].network ||| ~~~ c.pools.val[j].mask)) := by
  intro k
  induction k with
  | zero =>
    intro i ok1 hk hle res h hres
    rw [server.budget.default_broadcasts_legal_loop] at h
    simp only [not_lt_len i c.pools (by omega), ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact ⟨hres, fun j hj hij => by omega⟩
  | succ k ih =>
    intro i ok1 hk hle res h hres
    have hi : i.val < c.pools.val.length := by omega
    rw [server.budget.default_broadcasts_legal_loop] at h
    simp only [lt_len i c.pools hi, ↓reduceIte, DhcpEncode.slice_idx _ i hi, bind_ok, lift] at h
    obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
    obtain ⟨i7, hi7, hi7v⟩ := succ_ok i c.pools.val.length hi (slice_max c.pools)
    rw [hi7, bind_ok] at h
    have := ih i7 _ (by omega) (by omega) res h hres
    rw [hi7v] at this
    obtain ⟨hand, hrest⟩ := this
    simp only [Bool.and_eq_true] at hand
    refine ⟨hand.1, fun j hj hij => ?_⟩
    by_cases hji : j = i.val
    · subst hji
      rw [hand.2] at hb1
      exact broadcast_legal_spec { c with } hc _ hb1
    · exact hrest j hj (by omega)

/-- What `fits` establishes of broadcast addresses. -/
theorem fits_bcast (c : server.config.Config) (hc : CfgOk c) :
    (∀ sp ∈ allSpans c 28#u8, LegalB c (Dhcp.word32 (spanOf c.values.val sp) 0)) ∧
    (codesHas c.recognized (oct 28#u8) = true →
      ∀ j (hj : j < c.pools.val.length),
        LegalB c (ip (c.pools.val[j].network ||| ~~~ c.pools.val[j].mask))) := by
  have h := hc.fits
  unfold server.budget.fits at h
  obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := DhcpEncode.bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  refine ⟨fun sp hsp => ?_, fun hr j hj => ?_⟩
  · unfold server.budget.configured_broadcasts_legal at hb1
    obtain ⟨n, hn, hb1⟩ := DhcpEncode.bind_eq_ok hb1
    have hnv := count_all_spec c 28#u8 n hn
    obtain ⟨-, hall⟩ := cbl_loop c hc n hnv _ 0#usize true rfl (by simp) true hb1 rfl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsp
    exact hall j hj (by simp)
  · unfold server.budget.default_broadcasts_legal at h
    rw [codes_has_spec, bind_ok, hr] at h
    simp only [↓reduceIte] at h
    exact (dbl_loop c hc _ 0#usize true rfl (by simp) true h rfl).2 j hj (by simp)

end DhcpServerBcast
