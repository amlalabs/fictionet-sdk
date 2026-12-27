import UdpLayer.Lemmas.Rfc.Find
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Effect.ZeroChecksum
import UdpLayer.Effect.QuotedSource
import UdpLayer.Effect.QuotedDestination
import UdpLayer.Effect.Sender
import DatagramsInterface.Effect.ErroredCoherence

/-! # ICMP error reports: the quoted addresses and the sender

`quoted_source_spec` and `quoted_destination_spec` read the addresses of the
datagram an ICMP error quotes; `sender_spec` finds the socket that sent it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpEffect DatagramsEffect

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A short IP quote still has no wire-level endpoint pair. A carrier must
validate a quote before offering endpoints to the transport. -/
theorem quoted_short_none (v4 : Bool) (header : Slice U8)
    (short : header.length < if v4 then 20 else 40) :
    Udp.Host.quotedAddrs v4 (octs header.val) = none := by
  cases v4
  · have hshort : ¬ 40 ≤ (octs header.val).length := by
      rw [octs_length]
      exact Nat.not_le_of_gt short
    simp only [Udp.Host.quotedAddrs, Bool.false_eq_true, ↓reduceIte, hshort, _root_.dite_false]
  · have hshort : ¬ 20 ≤ (octs header.val).length := by
      rw [octs_length]
      exact Nat.not_le_of_gt short
    simp only [Udp.Host.quotedAddrs, ↓reduceIte, hshort, _root_.dite_false]

/-- The typed endpoints and the original IP header determine the same address pair. -/
theorem quoted_addrs_match {v4 : Bool} {header : Slice U8}
    {endpoints : fictionet_interface_datagrams.DatagramEndpoints}
    (coherent : CoherentQuote v4 header endpoints) :
    ∃ q, Udp.Host.quotedAddrs v4 (octs header.val) = some q ∧
      SameIp (quotedSource endpoints) (quotedDestination endpoints) q ∧ q.isV6 = !v4 := by
  cases coherent with
  | v4 family minimum source_bytes destination_bytes =>
    have hlen : 20 ≤ (octs header.val).length := by rwa [octs_length]
    let q : Udp.IpAddrs :=
      .v4 (((octs header.val).drop 12).take 4) (((octs header.val).drop 16).take 4)
        (by simp only [List.length_take, List.length_drop]; omega)
        (by simp only [List.length_take, List.length_drop]; omega)
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [Udp.Host.quotedAddrs, family, ↓reduceIte, Bool.false_eq_true, hlen, _root_.dite_true, q]
    · simp only [q, quotedSource, quotedDestination, SameIp, source_bytes, destination_bytes,
        List.map_take, List.map_drop, and_self]
    · simp [q, Udp.IpAddrs.isV6, family]
  | v6 family minimum source_bytes destination_bytes =>
    have hlen : 40 ≤ (octs header.val).length := by rwa [octs_length]
    let q : Udp.IpAddrs :=
      .v6 (((octs header.val).drop 8).take 16) (((octs header.val).drop 24).take 16)
        (by simp only [List.length_take, List.length_drop]; omega)
        (by simp only [List.length_take, List.length_drop]; omega)
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [Udp.Host.quotedAddrs, family, ↓reduceIte, Bool.false_eq_true, hlen, _root_.dite_true, q]
    · simp only [q, quotedSource, quotedDestination, SameIp, source_bytes, destination_bytes,
        List.map_take, List.map_drop, and_self]
    · simp [q, Udp.IpAddrs.isV6, family]

/-- The source agrees with the original IP quote and its family. -/
structure QuotedSource (v4 : Bool) (header : Slice U8)
    (address : fictionet_core.addresses.Address) (q : Udp.IpAddrs) : Prop where
  addrs : Udp.Host.quotedAddrs v4 (octs header.val) = some q
  source : q.src = addrOcts address
  v6 : q.isV6 = !v4
  v4_source : v4 = true → ∃ a, address = .V4 a
  v6_source : v4 = false → ∃ a, address = .V6 a

theorem quoted_source_spec {v4 : Bool} {header : Slice U8}
    {endpoints : fictionet_interface_datagrams.DatagramEndpoints}
    (coherent : CoherentQuote v4 header endpoints) :
    ∃ source, quotedSourceCall endpoints = ok source ∧ ∃ q, QuotedSource v4 header source q := by
  obtain ⟨q, hwire, hs, hfamily⟩ := quoted_addrs_match coherent
  refine ⟨_, quoted_source_eq endpoints, q, {
    addrs := hwire
    source := ?_
    v6 := hfamily
    v4_source := ?_
    v6_source := ?_ }⟩
  · cases endpoints <;> cases q <;> simp [quotedSource, quotedDestination, SameIp] at hs <;>
      exact hs.1.symm
  · intro hv4
    cases coherent with
    | v4 => exact ⟨_, rfl⟩
    | v6 family => rw [family] at hv4; cases hv4
  · intro hv6
    cases coherent with
    | v4 family => rw [family] at hv6; cases hv6
    | v6 => exact ⟨_, rfl⟩

theorem quoted_destination_spec {v4 : Bool} {header : Slice U8} {q : Udp.IpAddrs}
    {endpoints : fictionet_interface_datagrams.DatagramEndpoints}
    (coherent : CoherentQuote v4 header endpoints)
    (header_read : Udp.Host.quotedAddrs v4 (octs header.val) = some q) :
    ∃ destination, quotedDestinationCall endpoints = ok destination ∧
      q.dst = addrOcts destination := by
  obtain ⟨q', hwire, hs, _⟩ := quoted_addrs_match coherent
  rw [header_read, Option.some.injEq] at hwire
  subst hwire
  refine ⟨_, quoted_destination_eq endpoints, ?_⟩
  cases endpoints <;> cases q <;> simp [quotedSource, quotedDestination, SameIp] at hs <;>
    exact hs.2.symm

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
        have remoteTotal : ∃ b1, MatchesRemoteRun s0.remote destination dst_port b1 := by
          cases s0.remote with
          | none => exact ⟨true, .unconnected⟩
          | some remote =>
            obtain ⟨rb, hrb, _⟩ := bound_to_spec (some remote.1) destination
            exact ⟨_, .connected hrb⟩
        obtain ⟨b1, hmr⟩ := remoteTotal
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

/-- The socket `Udp.sender` finds sent from the port asked for, which is not 0. -/
theorem sender_found {s : Udp X M P R AD} {port : U16} {source destination : fictionet_core.addresses.Address}
    {dst_port : U16} {j : Usize} (rows : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o)
    (run : Udp.sender mem s port source destination dst_port = ok (some j)) :
    ∃ sj, SenderAt mem s.rows port source destination dst_port j sj := by
  obtain ⟨n, count⟩ : ∃ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n := by
    unfold Udp.sender at run
    exact (Library.bind_ok_inv run).imp fun _ => And.left
  obtain ⟨_, again, found⟩ := sender_spec mem s port source destination dst_port n count rows
  cases Library.ok_inj (again.symm.trans run)
  exact found.2

end UdpLayerSim
