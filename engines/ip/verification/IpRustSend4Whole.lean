import IpRustSend4
import IpRustTransmit4
import IpSend4Whole

/-! # A whole IPv4 send that may be fragmented

`send4_whole_refines`: the engine's `send` on a request from an IPv4 source
to an IPv4 destination with Don't Fragment clear that is `Sendable4`, under
`Rel` and the stream's room for eight draws (owner decision 1: the stream
is below the end of its keystream), is the spec's `UpperStep` for
`Message.send`. The engine draws the Identification (`fresh_id_spec`):

* none is free for the tuple: busy; the spec admits nothing, since every
  whole datagram and every fragment needs a free Identification (RFC 6864
  4.3);
* one is: the datagram goes out whole (`transmit4_spec`) as
  `Transition.send4` when the successor fits; otherwise busy, and no
  successor of any choice fits, the host's one fragment of the same length
  included (`admitted_send4_whole`, `fragment_one_fits`).

When it goes, the datagram's Identification is the engine spec's choice
from the engine's stream (`IpSpec.IdDrawn`, RFC 7739 5), and the stream
moves on by the draws it took. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Send4Whole
variable {B : Type} (bytes : B → List U8)

theorem v4Identification_lt (P : List UInt8) : FictionetSpec.Ip.v4Identification P < 65536 := by
  have lt : ∀ i, FictionetSpec.Ip.byteAt P i < 256 := by
    intro i
    unfold FictionetSpec.Ip.byteAt
    cases P[i]? with
    | none => simp
    | some v => simpa using v.toNat_lt
  simp only [FictionetSpec.Ip.v4Identification, IpSpec.Interface.be16_eq]
  have := lt 4
  have := lt (4 + 1)
  omega


theorem drawFrom_le {draw : Nat → Nat} {taken : Nat → Bool} :
    ∀ fuel k r, IpSpec.drawFrom draw taken fuel k = some r → r.2 ≤ k + fuel
  | 0, k, r, h => by simp [IpSpec.drawFrom] at h
  | fuel + 1, k, r, h => by
    unfold IpSpec.drawFrom at h
    split at h
    · have := drawFrom_le fuel (k + 1) r h; omega
    · cases h; simp only; omega

/-- The engine's choice takes at most eight draws of the stream. -/
theorem choiceOf_draws_le {draw : Nat → Nat} {taken : Nat → Bool} {id n : Nat}
    (h : IpSpec.choiceOf draw taken = some (id, n)) : n ≤ 8 := by
  unfold IpSpec.choiceOf at h
  split at h
  · rename_i r e
    cases h
    simpa using drawFrom_le 8 0 _ e
  · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp h
    cases e; omega
/-- With every Identification of the tuple live, a send with Don't Fragment
clear has no admitted step. -/
theorem send4_all_taken {cfg : IpSpec.Config} {m : IpSpec.Machine} {req : IpSpec.Send}
    (v4 : req.ipv6 = false) (df : req.dontFragment = false) (ok : IpSpec.Sendable4 cfg m req)
    (all : ∀ id, id < 65536 → IpSpec.IdTaken m req id = true) :
    ¬ ∃ m', IpSpec.Admitted cfg m (.send req) m' := by
  rintro ⟨m', adm⟩
  have live : ∀ id, id < 65536 → ∃ e ∈ m.recent,
      e.1 = IpSpec.Key.v4 req.source req.destination req.protocol id ∧ m.now < e.2 := by
    intro id lt
    have := all id lt
    unfold IpSpec.IdTaken at this
    obtain ⟨e, mem, he⟩ := List.any_eq_true.mp this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact ⟨e, mem, he⟩
  rcases IpSpec.admitted_send4_whole v4 ok adm with
    ⟨P, -, -, emits, fresh, -⟩ | ⟨-, id, p, -, -, frag, -⟩
  · rcases fresh with atomic | unused
    · rw [emits.2.2.2.2.2.1, df] at atomic; cases atomic
    · obtain ⟨e, mem, key, now⟩ := live _ (v4Identification_lt P)
      have := unused e mem key; omega
  · obtain ⟨lt, -, unused, -⟩ := frag
    obtain ⟨e, mem, key, now⟩ := live id lt
    have := unused e mem key; omega


set_option maxHeartbeats 2000000 in
/-- `send` on a `Sendable4` request from an IPv4 source to an IPv4
destination with Don't Fragment clear, clipped to its buffers as `step`
does: the spec's `UpperStep` for `Message.send`, under `Rel` and the
stream's room for the eight draws of an Identification. When it goes, the
datagram's Identification is the engine spec's choice from the engine's
stream (`IdDrawn`), and the stream moves on by the draws it took. -/
theorem send4_whole_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst)
    (df : r.dont_fragment = false)
    (sb : IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r))
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ UpperStep bytes s m (.send (send bytes r)) b s' ∧
      (b = true → ∃ P hop routes draws,
        Rel bytes s' (m.sent4 (conf s.config Q S F H) (send bytes r) P hop routes) ∧
        IpSpec.IdDrawn .chacha20 (EntropyProofs.view s.ids) m (send bytes r) P draws ∧
        EntropyProofs.view s'.ids = (EntropyProofs.view s.ids).skip (4 * draws)) := by
  -- Clip the request to its buffers.
  obtain ⟨o, ho, _⟩ := held_clipped_spec bytes inst laws r.options
  obtain ⟨p, hp, _⟩ := held_clipped_spec bytes inst laws r.payload
  obtain ⟨r', hc, hin, hsame, -⟩ := send_clipped_spec bytes inst laws r
  have hr' : r' = { r with options := o, payload := p } := by
    unfold engine.Send.clipped at hc
    simp only [ho, hp, bind_ok, ok.injEq] at hc
    exact hc.symm
  have hs' : r'.source = .V4 src := by rw [hr']; exact hs
  have hd' : r'.destination = .V4 dst := by rw [hr']; exact hd
  have df' : r'.dont_fragment = false := by rw [hr']; exact df
  refine ⟨r', ?_⟩
  rw [← hsame] at sb ⊢
  clear hr' ho hp
  have v4 : (send bytes r').ipv6 = false := by simp [send, hd', isV6]
  have dfs : (send bytes r').dontFragment = false := by simp [send, df']
  have heldO : (send bytes r').options = held bytes r'.options := rfl
  have heldP : (send bytes r').payload = held bytes r'.payload := rfl
  have refusedStorage := refused_storage_eq bytes r'
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  have small : ¬ 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage := by
    obtain ⟨o40, -, size⟩ := sendable4_facts sb
    rw [heldO] at o40; rw [heldP] at size
    have l1 := length_addr r'.source
    have l2 := length_addr r'.destination
    rw [refusedStorage]
    split at l1 <;> split at l2 <;> omega
  obtain ⟨emtu, b1, he, hb1, hiff⟩ := sendable4_whole bytes inst laws s m rel r' hin src dst hs' hd'
  have b1t : b1 = true := hiff.mpr sb
  obtain ⟨o40, sender, total⟩ := sendable4_facts sb
  have rs : (send bytes r').source = a4 src := by simp [send, hs', addr]
  have rd : (send bytes r').destination = a4 dst := by simp [send, hd', addr]
  -- The Identification.
  obtain ⟨oid, hoid, choice⟩ := fresh_id_spec inst bytes s m rel src dst r'.protocol
    (send bytes r') rs rd rfl room
  rcases oid with _ | ⟨id, draws⟩
  · -- No Identification is free: busy, and the spec admits nothing.
    have all := fresh_id_none inst bytes s m rel src dst r'.protocol (send bytes r') rs rd rfl room
      hoid
    refine ⟨false, s, hc, ?_, ⟨rfl, HandlesStep.refl s, ?_⟩, by simp⟩
    · unfold send.Ip.send
      rw [hu]; simp only [decide_eq_false small, bind_ok, Bool.false_eq_true, ↓reduceIte]
      simp [hs', hd', he, hb1, b1t, df', hoid]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, send4_all_taken v4 dfs sb all⟩
  · -- Out whole, with the Identification drawn.
    have free : IpSpec.IdTaken m (send bytes r') id.val = false := by
      simp only [Option.map_some] at choice
      exact IpSpec.idChoice_free choice.symm
    obtain ⟨h, hh, hsrc, hdst, hproto, htos, hhop, hdf, hid, hdraws, hlen, hopts⟩ :=
      head_of4_spec bytes inst laws s r' hin dst hd' id draws
    have ropt : (send bytes r').options = octets (h.options.val.take h.options_len.val) := by
      rw [hopts, heldO.symm, List.take_of_length_le o40]
    have rttl : (send bytes r').hopLimit.getD m.ttl = h.hop_limit.val := by
      rw [hhop, rel.ttl]; simp only [send]; cases r'.hop_limit <;> rfl
    have drawsLe : draws.val ≤ 8 := by
      simp only [Option.map_some] at choice
      exact choiceOf_draws_le choice.symm
    obtain ⟨t, s', P, run, cfg, handles, emits, ident, out⟩ :=
      transmit4_spec bytes inst laws s m rel h r'.payload hin.2 src dst (by rw [hsrc, hs'])
        (by rw [hdst, hd']) hlen (send bytes r') rs rd (by rw [htos]; rfl)
        (by rw [hproto]; rfl) (by rw [dfs, hdf, df']) rttl ropt sender rfl total
        (fun _ => ⟨by rw [hid]; exact free, by rw [hdraws]; omega⟩)
    refine ⟨t, s', hc, ?_, ⟨cfg, handles, ?_⟩, ?_⟩
    · unfold send.Ip.send
      rw [hu]; simp only [decide_eq_false small, bind_ok, Bool.false_eq_true, ↓reduceIte]
      simp [hs', hd', he, hb1, b1t, df', hoid, hh, run]
    · by_cases taken : t = true
      · rw [ite_yes taken] at out ⊢
        obtain ⟨hop, routes, nh, fits, rel', -⟩ := out
        exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.send4 m _ P hop routes sb emits
          (IpSpec.idTaken_false (by rw [ident, hid]; exact free)) nh) fits, rel'⟩
      · rw [ite_no taken] at out ⊢
        obtain ⟨same, none⟩ := out
        refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
        rcases IpSpec.admitted_send4_whole v4 sb adm with ⟨P', hop, rs', e', -, nh', rfl, fits⟩ |
          ⟨-, id', q, hop, rs', -, qlen, nh', rfl, fits⟩
        · exact none P' hop rs' e' nh' fits
        · exact none P hop rs' emits nh' ((IpSpec.fragment_one_fits dfs emits qlen).mp fits)
    · intro taken
      rw [ite_yes taken] at out
      obtain ⟨hop, routes, -, -, rel', ids'⟩ := out
      refine ⟨P, hop, routes, draws.val, rel', ?_, ?_⟩
      · exact fresh_id_drawn inst bytes s m rel src dst r'.protocol (send bytes r') rs rd rfl room
          hoid P (by rw [emits.2.2.2.2.2.1, dfs]) (by rw [ident, hid])
      · rw [ids', hdf, df', hdraws]; rfl

#print axioms IpRust.send4_all_taken
#print axioms IpRust.send4_whole_refines
end Send4Whole

end IpRust
