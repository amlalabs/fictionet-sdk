import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.Find
import UdpLayer.Lemmas.Rfc.IpRecord

/-! # ICMP error reports: the quoted addresses and the sender

`quoted_source_spec` and `quoted_destination_spec` read the addresses of the
datagram an ICMP error quotes; `sender_loop_spec` finds the socket that sent
it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem quoted_source_loop_spec (h : Slice U8) (h40 : 40 ≤ h.length) :
    ∀ (k : Nat) (i : Usize) (a : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → a.val[j]? = h.val[8 + j]?) →
      ∃ a', quoted_source_loop h a i = ok a' ∧ a'.val = (h.val.drop 8).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i a hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨a, ?_, ?_⟩
    · rw [quoted_source_loop]; simp [hlt]
    · apply List.ext_getElem
      · simp; simp only [Slice.length] at h40; omega
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj1; exact hj1
        have hp := hprev j (by omega)
        have hlen : 8 + j < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
        simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i a hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok 8#usize i (by scalar_tac)
    have hi1v' : i1.val = 8 + i.val := by simpa using hi1v
    have hi1lt : i1.val < h.length := by omega
    have hidx := index_ok h i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec a i (h.val[i1.val]'hi1lt)
      (by show i.val < a.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < a.val.length := by simp; omega
        have hlen2 : 8 + i.val < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1
        simp only [hi1v']
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [quoted_source_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

/-- The source address `src` read from the quoted header `h` is the source
of `rfc/udp`'s quoted addresses `q`, of the family `v4` says. -/
structure QuotedSource (v4 : Bool) (h : Slice U8) (src : fictionet_core.addresses.Address)
    (q : Udp.IpAddrs) : Prop where
  /-- `rfc/udp` reads the quoted addresses `q`. -/
  addrs : Udp.Host.quotedAddrs v4 (octs h.val) = some q
  /-- Their source is `src`. -/
  source : q.src = addrOcts src
  /-- Their family. -/
  v6 : q.isV6 = !v4
  /-- An IPv4 source when `v4`. -/
  v4_source : v4 = true → ∃ a, src = .V4 a
  /-- An IPv6 source otherwise. -/
  v6_source : v4 = false → ∃ a, src = .V6 a

theorem quoted_source_spec (v4 : Bool) (h : Slice U8) :
    ∃ o, quoted_source v4 h = ok o ∧
      match o with
      | none => Udp.Host.quotedAddrs v4 (octs h.val) = none
      | some src => ∃ q, QuotedSource v4 h src q := by
  cases v4
  · by_cases h40 : 40 ≤ h.length
    · have h40v : 40 ≤ h.val.length := h40
      have hlt : ¬ Slice.len h < 40#usize := by
        have := slice_len_val h; scalar_tac
      obtain ⟨a', hloop, ha'v⟩ := quoted_source_loop_spec h h40 16 0#usize
        (Std.Array.repeat 16#usize 0#u8) rfl (by simp) (fun j hj => by simp at hj)
      have hlen : 40 ≤ (octs h.val).length := by rw [octs_length]; exact h40
      refine ⟨some (.V6 a'), ?_,
        .v6 (((octs h.val).drop 8).take 16) (((octs h.val).drop 24).take 16)
          (by simp; omega) (by simp; omega),
          { addrs := ?_, source := ?_, v6 := rfl, v4_source := (fun c => by cases c),
            v6_source := fun _ => ⟨a', rfl⟩ }⟩
      · unfold quoted_source; simp [hlt, hloop]
      · simp [Udp.Host.quotedAddrs, h40v]
      · simp only [Udp.IpAddrs.src, addrOcts, ha'v, List.map_take, List.map_drop]
    · have h40v : ¬ 40 ≤ h.val.length := h40
      have hlt : Slice.len h < 40#usize := by
        have := slice_len_val h; scalar_tac
      refine ⟨none, ?_, by simp [Udp.Host.quotedAddrs, h40v]⟩
      unfold quoted_source; simp [hlt]
  · by_cases h20 : 20 ≤ h.length
    · have h20v : 20 ≤ h.val.length := h20
      have hlt : ¬ Slice.len h < 20#usize := by
        have := slice_len_val h; scalar_tac
      have h12 : (12#usize).val < h.length := by show 12 < h.length; omega
      have h13 : (13#usize).val < h.length := by show 13 < h.length; omega
      have h14 : (14#usize).val < h.length := by show 14 < h.length; omega
      have h15 : (15#usize).val < h.length := by show 15 < h.length; omega
      set a4 : Std.Array U8 4#usize :=
        Std.Array.make 4#usize [h.val[12]'h12, h.val[13]'h13, h.val[14]'h14, h.val[15]'h15] (by simp)
      refine ⟨some (.V4 a4), ?_,
        .v4 (((octs h.val).drop 12).take 4) (((octs h.val).drop 16).take 4)
          (by simp; omega) (by simp; omega),
          { addrs := ?_, source := ?_, v6 := rfl, v4_source := fun _ => ⟨a4, rfl⟩,
            v6_source := (fun c => by cases c) }⟩
      · unfold quoted_source
        simp [hlt, index_ok h 12#usize h12, index_ok h 13#usize h13,
          index_ok h 14#usize h14, index_ok h 15#usize h15, a4]
      · simp [Udp.Host.quotedAddrs, h20v]
      · simp only [Udp.IpAddrs.src, addrOcts, a4, Std.Array.make, List.map_take, List.map_drop]
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2
          simp only [List.getElem_take, List.getElem_drop]
          have hj4 : j < 4 := by simpa using hj2
          interval_cases j <;> simp
    · have h20v : ¬ 20 ≤ h.val.length := h20
      have hlt : Slice.len h < 20#usize := by
        have := slice_len_val h; scalar_tac
      refine ⟨none, ?_, by simp [Udp.Host.quotedAddrs, h20v]⟩
      unfold quoted_source; simp [hlt]

theorem quoted_destination_loop_spec (h : Slice U8) (h40 : 40 ≤ h.length) :
    ∀ (k : Nat) (i : Usize) (a : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → a.val[j]? = h.val[24 + j]?) →
      ∃ a', quoted_destination_loop h a i = ok a' ∧ a'.val = (h.val.drop 24).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i a hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨a, ?_, ?_⟩
    · rw [quoted_destination_loop]; simp [hlt]
    · apply List.ext_getElem
      · simp; simp only [Slice.length] at h40; omega
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj1; exact hj1
        have hp := hprev j (by omega)
        have hlen : 24 + j < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
        simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i a hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok 24#usize i (by scalar_tac)
    have hi1v' : i1.val = 24 + i.val := by simpa using hi1v
    have hi1lt : i1.val < h.length := by omega
    have hidx := index_ok h i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec a i (h.val[i1.val]'hi1lt)
      (by show i.val < a.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < a.val.length := by simp; omega
        have hlen2 : 24 + i.val < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1
        simp only [hi1v']
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [quoted_destination_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

theorem quoted_destination_spec (v4 : Bool) (h : Slice U8) {q : Udp.IpAddrs}
    (hq : Udp.Host.quotedAddrs v4 (octs h.val) = some q) :
    ∃ dst, quoted_destination v4 h = ok (some dst) ∧ q.dst = addrOcts dst := by
  cases v4
  · have h40 : 40 ≤ h.length := by
      simp only [Udp.Host.quotedAddrs, Bool.false_eq_true, ↓reduceIte, octs_length] at hq
      split at hq
      · assumption
      · cases hq
    have h40v : 40 ≤ h.val.length := h40
    have hlt : ¬ Slice.len h < 40#usize := by have := slice_len_val h; scalar_tac
    obtain ⟨a', hloop, ha'v⟩ := quoted_destination_loop_spec h h40 16 0#usize
      (Std.Array.repeat 16#usize 0#u8) rfl (by simp) (fun j hj => by simp at hj)
    simp only [Udp.Host.quotedAddrs, Bool.false_eq_true, ↓reduceIte, octs_length, h40v, ↓reduceDIte,
      Option.some.injEq] at hq
    subst hq
    refine ⟨.V6 a', by unfold quoted_destination; simp [hlt, hloop], ?_⟩
    simp only [Udp.IpAddrs.dst, addrOcts, ha'v, List.map_take, List.map_drop]
  · have h20 : 20 ≤ h.length := by
      simp only [Udp.Host.quotedAddrs, ↓reduceIte, octs_length] at hq
      split at hq
      · assumption
      · cases hq
    have h20v : 20 ≤ h.val.length := h20
    have hlt : ¬ Slice.len h < 20#usize := by have := slice_len_val h; scalar_tac
    have h16 : (16#usize).val < h.length := by show 16 < h.length; omega
    have h17 : (17#usize).val < h.length := by show 17 < h.length; omega
    have h18 : (18#usize).val < h.length := by show 18 < h.length; omega
    have h19 : (19#usize).val < h.length := by show 19 < h.length; omega
    set a4 : Std.Array U8 4#usize :=
      Std.Array.make 4#usize [h.val[16]'h16, h.val[17]'h17, h.val[18]'h18, h.val[19]'h19] (by simp)
    simp only [Udp.Host.quotedAddrs, ↓reduceIte, octs_length, h20v, ↓reduceDIte,
      Option.some.injEq] at hq
    subst hq
    refine ⟨.V4 a4, by unfold quoted_destination; simp [hlt, index_ok h 16#usize h16,
      index_ok h 17#usize h17, index_ok h 18#usize h18, index_ok h 19#usize h19, a4], ?_⟩
    simp only [Udp.IpAddrs.dst, addrOcts, a4, Std.Array.make, List.map_take, List.map_drop]
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_take, List.getElem_drop]
      have hj4 : j < 4 := by simpa using hj2
      interval_cases j <;> simp

theorem zero_checksum_spec (q : Slice U8) :
    zero_checksum q = ok (match octs q.val with
      | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
      | _ => false) := by
  by_cases h8 : 8 ≤ q.length
  · have h8v : 8 ≤ q.val.length := h8
    have hlt : ¬ Slice.len q < 8#usize := by have := slice_len_val q; scalar_tac
    generalize hq : q.val = l at h8v
    refine match l, hq, h8v with
      | _ :: _ :: _ :: _ :: _ :: _ :: b6 :: b7 :: rest, hq, _ => ?_
      | [], _, h8v | [_], _, h8v | [_, _], _, h8v | [_, _, _], _, h8v | [_, _, _, _], _, h8v | [_, _, _, _, _], _, h8v | [_, _, _, _, _, _], _, h8v | [_, _, _, _, _, _, _], _, h8v => by simp at h8v
    have h6 : Slice.index_usize q 6#usize = ok b6 := by
      rw [index_ok q 6#usize (by show 6 < q.length; omega)]; simp [hq]
    have h7 : Slice.index_usize q 7#usize = ok b7 := by
      rw [index_ok q 7#usize (by show 7 < q.length; omega)]; simp [hq]
    unfold zero_checksum
    simp only [hlt, ↓reduceIte, h6, bind_ok, h7, hq, List.map_cons, Result.ok.injEq]
    have hz : ∀ b : U8, decide (b = 0#u8) = ((⟨b.bv⟩ : UInt8) == 0) := fun b => by
      by_cases h : b = 0#u8
      · subst h; rfl
      · have hne : (⟨b.bv⟩ : UInt8) ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by
          have := congrArg UInt8.toNat e; simpa [UInt8.toNat] using this))
        simp [h, hne]
    simp [hz]
  · have h8v : ¬ 8 ≤ q.val.length := h8
    have hlt : Slice.len q < 8#usize := by have := slice_len_val q; scalar_tac
    unfold zero_checksum
    simp only [hlt, ↓reduceIte, Result.ok.injEq]
    generalize hl : q.val = l
    rw [hl] at h8v
    refine match l, h8v with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h8v => by simp at h8v
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl

/-- Place `j` of the rows `t` holds the socket `sj` that sent from `source`
port `port` to `destination` port `dst_port`: bound to that port, its address
matching `source` and its remote matching the destination. -/
structure SenderAt (t : R) (port : U16) (source destination : fictionet_core.addresses.Address)
    (dst_port : U16) (j : Usize) (sj : Socket M P) : Prop where
  /-- The place holds `sj`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some sj)
  /-- Its port. -/
  port_eq : sj.port = port
  /-- A bound port. -/
  port_ne : port ≠ 0#u16
  /-- Its address matches the source. -/
  bound : bound_to sj.address source = ok true
  /-- Its remote matches the destination. -/
  remote_ok : matches_remote sj.remote destination dst_port = ok true

/-- `sender_loop` from `at'` answered row `j`: at or after `at'`, below `n`,
and holding a socket that sent from `source` port `port` to `destination`. -/
structure SenderFound (t : R) (port : U16) (source destination : fictionet_core.addresses.Address)
    (dst_port : U16) (n at' j : Usize) : Prop where
  /-- At or after where the loop started. -/
  from_at : at'.val ≤ j.val
  /-- Below the count. -/
  below : j.val < n.val
  /-- The row holds the sender. -/
  sender : ∃ sj, SenderAt mem t port source destination dst_port j sj

theorem sender_loop_spec
    (t : R) (port : U16) (source destination : fictionet_core.addresses.Address) (dst_port : U16)
    (n : Usize) (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ r, Udp.sender_loop mem
          t port source destination dst_port n at' = ok r ∧
        match r with
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < n.val → ∀ sj,
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some sj) →
            ¬ (sj.port = port ∧ port ≠ 0#u16 ∧ bound_to sj.address source = ok true ∧
              matches_remote sj.remote destination dst_port = ok true)
        | some j => SenderFound mem t port source destination dst_port n at' j := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨none, by rw [Udp.sender_loop]; simp [hlt], fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, hro⟩ := hR at'
    rcases o with _ | s0
    · obtain ⟨r, hr, hrm⟩ := ih at1 (by omega) (by omega)
      refine ⟨r, by rw [Udp.sender_loop]; simp [hlt, hro, hat1, hr], ?_⟩
      rcases r with _ | j
      · intro j hj1 hj2 sj hsj
        by_cases e : j = at'
        · subst e; rw [hro] at hsj; simp at hsj
        · exact hrm j (by have : j.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hj2 sj hsj
      · exact { from_at := (by have := hrm.from_at; omega), below := hrm.below, sender := hrm.sender }
    · obtain ⟨b, hb, -⟩ := bound_to_spec s0.address source
      obtain ⟨b1, hb1, -⟩ := matches_remote_spec s0.remote destination dst_port
      by_cases hhit : (((s0.port = port) && (port != 0#u16)) && b) && b1 = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hhit
        obtain ⟨⟨⟨hp, h0⟩, rfl⟩, rfl⟩ := hhit
        refine ⟨some at', ?_, ?_⟩
        · rw [Udp.sender_loop]
          simp [hlt, hro, hb, hb1, hp, h0]
        · exact {
            from_at := le_refl _, below := hltv,
            sender := ⟨s0, { row := hro, port_eq := hp, port_ne := h0, bound := hb, remote_ok := hb1 }⟩ }
      · have hhitF : ((((s0.port = port) && (port != 0#u16)) && b) && b1) = false := by simpa using hhit
        obtain ⟨r, hr, hrm⟩ := ih at1 (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [Udp.sender_loop]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hb, hb1, hhitF, Bool.false_eq_true, hat1, hr]
        · rcases r with _ | j
          · intro j hj1 hj2 sj hsj hmatch
            by_cases e : j = at'
            · subst e
              rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              obtain ⟨hp, h0, hbt, hmr⟩ := hmatch
              rw [hb, Result.ok.injEq] at hbt; subst hbt
              rw [hb1, Result.ok.injEq] at hmr; subst hmr
              simp [hp, h0] at hhitF
            · exact hrm j (by have : j.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hj2 sj hsj hmatch
          · exact { from_at := (by have := hrm.from_at; omega), below := hrm.below, sender := hrm.sender }

end UdpLayerSim
