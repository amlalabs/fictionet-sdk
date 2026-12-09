import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.Find
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Effect.ZeroChecksum
import UdpLayer.Effect.QuotedSource
import UdpLayer.Effect.QuotedDestination
import UdpLayer.Effect.Sender

/-! # ICMP error reports: the quoted addresses and the sender

`quoted_source_spec` and `quoted_destination_spec` read the addresses of the
datagram an ICMP error quotes; `sender_spec` finds the socket that sent it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpEffect
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

private theorem quoted_source_fold (h : Slice U8) (h40 : 40 ≤ h.length) :
    ∃ a', Loop.LoopFold 16#usize (QuotedSourceStep h) 0#usize
        (Std.Array.repeat 16#usize 0#u8) a' ∧
      a'.val = (h.val.drop 8).take 16 :=
  Loop.LoopFold.exists_of_invariant
    (n := 16#usize) (Step := QuotedSourceStep h)
    (fun (i : Usize) (a : Std.Array U8 16#usize) =>
      i.val ≤ 16 ∧ ∀ j, j < i.val → a.val[j]? = h.val[8 + j]?)
    (fun (a : Std.Array U8 16#usize) => a.val = (h.val.drop 8).take 16)
    (i := 0#usize) (s := Std.Array.repeat 16#usize 0#u8)
    ⟨by simp, fun j hj => by simp at hj⟩
    (fun i i1 a hlt hi1 ⟨_, hprev⟩ => by
      have hi1v : i1.val = i.val + 1 := by
        obtain ⟨i1', h', hv⟩ := Loop.loopIndex_next i 16#usize hlt
        rw [h'] at hi1
        cases Library.ok_inj hi1
        exact hv
      have hilt : i.val < 16 := hlt
      obtain ⟨off, hoff, hoffv⟩ := add_ok 8#usize i (by scalar_tac)
      have hoffv' : off.val = 8 + i.val := by simpa using hoffv
      have hofflt : off.val < h.length := by omega
      have hidx := index_ok h off hofflt
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec a i (h.val[off.val]'hofflt)
        (by show i.val < a.val.length; simp; omega))
      refine ⟨a1, .copy hoff hidx ha1, by omega, fun j hj => ?_⟩
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < a.val.length := by simp; omega
        have hlen2 : 8 + i.val < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1
        simp only [hoffv']
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    (fun i a hge ⟨_, hprev⟩ => by
      have hge16 : ¬ i.val < 16 := hge
      apply List.ext_getElem
      · simp; simp only [Slice.length] at h40; omega
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj1; exact hj1
        have hp := hprev j (by omega)
        have hlen : 8 + j < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
        simpa [List.getElem_take, List.getElem_drop] using hp)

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
      obtain ⟨a', hloop, ha'v⟩ := quoted_source_fold h h40
      have hlen : 40 ≤ (octs h.val).length := by rw [octs_length]; exact h40
      refine ⟨some (.V6 a'), quoted_source_of_run (.v6_read hlt hloop),
        .v6 (((octs h.val).drop 8).take 16) (((octs h.val).drop 24).take 16)
          (by simp; omega) (by simp; omega),
          { addrs := ?_, source := ?_, v6 := rfl, v4_source := (fun c => by cases c),
            v6_source := fun _ => ⟨a', rfl⟩ }⟩
      · simp [Udp.Host.quotedAddrs, h40v]
      · simp only [Udp.IpAddrs.src, addrOcts, ha'v, List.map_take, List.map_drop]
    · have h40v : ¬ 40 ≤ h.val.length := h40
      have hlt : Slice.len h < 40#usize := by
        have := slice_len_val h; scalar_tac
      exact ⟨none, quoted_source_of_run (.v6_short hlt), by simp [Udp.Host.quotedAddrs, h40v]⟩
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
      refine ⟨some (.V4 a4),
        quoted_source_of_run (.v4_read hlt
          { at12 := index_ok h 12#usize h12, at13 := index_ok h 13#usize h13,
            at14 := index_ok h 14#usize h14, at15 := index_ok h 15#usize h15 }),
        .v4 (((octs h.val).drop 12).take 4) (((octs h.val).drop 16).take 4)
          (by simp; omega) (by simp; omega),
          { addrs := ?_, source := ?_, v6 := rfl, v4_source := fun _ => ⟨a4, rfl⟩,
            v6_source := (fun c => by cases c) }⟩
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
      exact ⟨none, quoted_source_of_run (.v4_short hlt), by simp [Udp.Host.quotedAddrs, h20v]⟩

private theorem quoted_destination_fold (h : Slice U8) (h40 : 40 ≤ h.length) :
    ∃ a', Loop.LoopFold 16#usize (QuotedDestinationStep h) 0#usize
        (Std.Array.repeat 16#usize 0#u8) a' ∧
      a'.val = (h.val.drop 24).take 16 :=
  Loop.LoopFold.exists_of_invariant
    (n := 16#usize) (Step := QuotedDestinationStep h)
    (fun (i : Usize) (a : Std.Array U8 16#usize) =>
      i.val ≤ 16 ∧ ∀ j, j < i.val → a.val[j]? = h.val[24 + j]?)
    (fun (a : Std.Array U8 16#usize) => a.val = (h.val.drop 24).take 16)
    (i := 0#usize) (s := Std.Array.repeat 16#usize 0#u8)
    ⟨by simp, fun j hj => by simp at hj⟩
    (fun i i1 a hlt hi1 ⟨_, hprev⟩ => by
      have hi1v : i1.val = i.val + 1 := by
        obtain ⟨i1', h', hv⟩ := Loop.loopIndex_next i 16#usize hlt
        rw [h'] at hi1
        cases Library.ok_inj hi1
        exact hv
      have hilt : i.val < 16 := hlt
      obtain ⟨off, hoff, hoffv⟩ := add_ok 24#usize i (by scalar_tac)
      have hoffv' : off.val = 24 + i.val := by simpa using hoffv
      have hofflt : off.val < h.length := by omega
      have hidx := index_ok h off hofflt
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec a i (h.val[off.val]'hofflt)
        (by show i.val < a.val.length; simp; omega))
      refine ⟨a1, .copy hoff hidx ha1, by omega, fun j hj => ?_⟩
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < a.val.length := by simp; omega
        have hlen2 : 24 + i.val < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1
        simp only [hoffv']
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    (fun i a hge ⟨_, hprev⟩ => by
      have hge16 : ¬ i.val < 16 := hge
      apply List.ext_getElem
      · simp; simp only [Slice.length] at h40; omega
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj1; exact hj1
        have hp := hprev j (by omega)
        have hlen : 24 + j < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
        simpa [List.getElem_take, List.getElem_drop] using hp)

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
    obtain ⟨a', hloop, ha'v⟩ := quoted_destination_fold h h40
    simp only [Udp.Host.quotedAddrs, Bool.false_eq_true, ↓reduceIte, octs_length, h40v, ↓reduceDIte,
      Option.some.injEq] at hq
    subst hq
    refine ⟨.V6 a', quoted_destination_of_run (.v6_read hlt hloop), ?_⟩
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
    refine ⟨.V4 a4,
      quoted_destination_of_run (.v4_read hlt
        { at16 := index_ok h 16#usize h16, at17 := index_ok h 17#usize h17,
          at18 := index_ok h 18#usize h18, at19 := index_ok h 19#usize h19 }), ?_⟩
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
    rw [zero_checksum_of_run (.read hlt h6 h7)]
    simp only [hq, List.map_cons, Result.ok.injEq]
    have hz : ∀ b : U8, decide (b = 0#u8) = ((⟨b.bv⟩ : UInt8) == 0) := fun b => by
      by_cases h : b = 0#u8
      · subst h; rfl
      · have hne : (⟨b.bv⟩ : UInt8) ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by
          have := congrArg UInt8.toNat e; simpa [UInt8.toNat] using this))
        simp [h, hne]
    simp [hz]
  · have h8v : ¬ 8 ≤ q.val.length := h8
    have hlt : Slice.len q < 8#usize := by have := slice_len_val q; scalar_tac
    rw [zero_checksum_of_run (.short hlt)]
    simp only [Result.ok.injEq]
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

/-- `Udp.sender` locates a socket matching the quoted datagram, or proves none exists. -/
theorem sender_spec
    (s : Udp X M P R AD) (port : U16) (source destination : fictionet_core.addresses.Address)
    (dst_port : U16) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o) :
    ∃ r, Udp.sender mem s port source destination dst_port = ok r ∧
      match r with
      | none => ∀ j : Usize, j.val < n.val → ∀ sj,
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) →
          ¬ (sj.port = port ∧ port ≠ 0#u16 ∧ bound_to sj.address source = ok true ∧
            matches_remote sj.remote destination dst_port = ok true)
      | some j => j.val < n.val ∧ ∃ sj,
          SenderAt mem s.rows port source destination dst_port j sj := by
  obtain ⟨r, hloop⟩ := Loop.LoopFirst.exists_of_step (n := n)
    (Skip := SenderSkip mem s.rows port source destination dst_port)
    (Hit := SenderHit mem s.rows port source destination dst_port)
    (dflt := none) (start := 0#usize) (fun i _ _ => by
      obtain ⟨o, hro⟩ := hR i
      rcases o with _ | s0
      · exact Or.inl (.empty hro)
      · obtain ⟨b, hb, -⟩ := bound_to_spec s0.address source
        obtain ⟨b1, hb1, -⟩ := matches_remote_spec s0.remote destination dst_port
        have hmr := matches_remote_to_run hb1
        cases hcond : (((s0.port = port) && (port != 0#u16)) && b) && b1 with
        | true => exact Or.inr ⟨some i, .found hro hb hmr hcond⟩
        | false => exact Or.inl (.mismatch hro hb hmr hcond))
  refine ⟨r, sender_of_run (.mk hcnt hloop), ?_⟩
  match hloop with
  | .none (all := hall) =>
    intro j hj sj hsj hmatch
    have hsk := hall j (by simp) hj
    match hsk with
    | .empty (row := hnone) =>
      rw [hnone] at hsj; simp at hsj
    | .mismatch (sk := s') (row := hsome) (bound := hb) (remote_run := hmr) (no_hit := hno) =>
      rw [hsome, Result.ok.injEq, Option.some.injEq] at hsj; subst s'
      obtain ⟨hp, h0, hbt, hmr'⟩ := hmatch
      rw [hb, Result.ok.injEq] at hbt; subst hbt
      have hmr_ok := matches_remote_of_run hmr
      rw [hmr', Result.ok.injEq] at hmr_ok; subst hmr_ok
      simp [hp, h0] at hno
  | .hit (below := hbelow) (at_i := hat) .. =>
    have hh := hat
    match hh with
    | .found (sk := s0) (row := hsome) (bound := hb) (remote_run := hmr) (hit := hhit) =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hhit
      obtain ⟨⟨⟨hp, h0⟩, rfl⟩, rfl⟩ := hhit
      exact ⟨hbelow, s0,
        { row := hsome, port_eq := hp, port_ne := h0, bound := hb,
          remote_ok := matches_remote_of_run hmr }⟩

end UdpLayerSim
