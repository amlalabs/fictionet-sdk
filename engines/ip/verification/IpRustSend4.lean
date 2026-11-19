import IpRustSendLeaves
import IpRustClip

/-! # A send of an IPv4 datagram with Don't Fragment set

`send4_df_refines`: the engine's `send` on any request from an IPv4 source
to an IPv4 destination with Don't Fragment set, under `Rel` only, is the
spec's `UpperStep` for `Message.send`. The request is first clipped to its
buffers (`send_clipped_spec`), as `step` does. Then:

* its refusal would count 2^64 octets or more (`uncountable`): no send is
  `Sendable4` and no refusal fits, so the spec admits nothing and the engine
  is unchanged;
* it is `Sendable4`: it goes out whole (`transmit4_spec`) as
  `Transition.send4` when the successor fits, and otherwise no successor of
  any choice fits and the engine is unchanged;
* it is not: it is handed back refused (`Transition.refuse`) when the
  refusal fits, and otherwise the engine is unchanged.

`admitted_send4_df` (spec side): every admitted step of such a send is a
`send4` successor, or a refusal of a send that is not `Sendable4`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpSpec

/-- Every admitted step of an IPv4 send with Don't Fragment set: a whole
datagram through a next hop (`Transition.send4`), or the refusal of a send
that is not `Sendable4`. A Don't Fragment datagram is never fragmented
(RFC 791 3.2), and a send is an upper message, so never congested. -/
theorem admitted_send4_df {cfg : Config} {m m' : Machine} {req : Send}
    (v4 : req.ipv6 = false) (df : req.dontFragment = true)
    (h : Admitted cfg m (.send req) m') :
    (Sendable4 cfg m req ∧ ∃ P hop rs, Emits4 m req P ∧
        NextHop cfg m false req.source req.destination req.tos hop rs ∧
        m' = m.sent4 cfg req P hop rs ∧ m'.Fits cfg) ∨
      (¬ Sendable4 cfg m req ∧ m' = m.emit (.refused req) ∧ m'.Fits cfg) := by
  cases h with
  | accept t room =>
    cases t with
    | send4 _ P hop rs ok emits _ route => exact .inl ⟨ok, P, hop, rs, emits, route, rfl, room⟩
    | send6 _ _ _ _ ok => exact absurd ok.1 (by rw [v4]; simp)
    | sendFragments4 _ _ _ _ _ _ enabled => exact absurd enabled (by rw [df]; simp)
    | sendFragments6 _ _ _ _ _ family => exact absurd family (by rw [v4]; simp)
    | refuse _ bad => exact .inr ⟨bad.1, rfl, room⟩
  | congested lower => exact lower.elim

end IpSpec

namespace IpRust

section Send4
variable {B : Type} (bytes : B → List U8)

/-- A `Sendable4` request's options are at most 40 octets, meet the sender
rules as asked, and its datagram is at most 65535 octets. -/
theorem sendable4_facts {cfg : IpSpec.Config} {m : IpSpec.Machine} {req : IpSpec.Send}
    (ok : IpSpec.Sendable4 cfg m req) :
    req.options.length ≤ 40 ∧
      (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true) ∧
      20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535 := by
  obtain ⟨_, src4, _, _, _, _, _, _, _, _, _, o40, sopts, _, _, size, _⟩ := ok
  exact ⟨o40, ((IpSpec.sendOptions4_iff m req src4 o40).mp sopts).1,
    le_trans size (Nat.min_le_right _ _)⟩

set_option maxHeartbeats 2000000 in
/-- `send` on any request from an IPv4 source to an IPv4 destination with
Don't Fragment set, clipped to its buffers as `step` does: the spec's
`UpperStep` for `Message.send`, under `Rel` only. -/
theorem send4_df_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst)
    (df : r.dont_fragment = true) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ UpperStep bytes s m (.send (send bytes r)) b s' := by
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
  have df' : r'.dont_fragment = true := by rw [hr']; exact df
  refine ⟨r', ?_⟩
  rw [← hsame]
  clear hr' ho hp
  have v4 : (send bytes r').ipv6 = false := by simp [send, hd', isV6]
  have dfs : (send bytes r').dontFragment = true := by simp [send, df']
  have not6 : ¬ IpSpec.Sendable6 (conf s.config Q S F H) m (send bytes r') :=
    fun h6 => absurd h6.1 (by rw [v4]; simp)
  have budget : s.config.state_budget.val < 2 ^ 64 := by
    have := s.config.state_budget.hBounds; simpa using this
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have refusedStorage := refused_storage_eq bytes r'
  have heldO : (send bytes r').options = held bytes r'.options := rfl
  have heldP : (send bytes r').payload = held bytes r'.payload := rfl
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  by_cases big : 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage
  · -- Uncountable: busy, and the spec admits nothing.
    refine ⟨false, s, hc, by unfold send.Ip.send; rw [hu]; simp only [decide_eq_true big, bind_ok, ↓reduceIte], rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun ⟨m', adm⟩ => ?_⟩
    rcases IpSpec.admitted_send4_df v4 dfs adm with ⟨ok, -⟩ | ⟨-, rfl, fits⟩
    · obtain ⟨o40, -, size⟩ := sendable4_facts ok
      rw [heldO] at o40; rw [heldP] at size
      have l1 := length_addr r'.source
      have l2 := length_addr r'.destination
      rw [refusedStorage] at big
      split at l1 <;> split at l2 <;> omega
    · have := fits.1
      rw [storage_emit, rel.storage, bv] at this
      simp only [output] at big
      omega
  · have small : (output bytes (.Refused r')).storage < 2 ^ 64 := by omega
    obtain ⟨emtu, b1, he, hb1, hiff⟩ := sendable4_whole bytes inst laws s m rel r' hin src dst hs' hd'
    by_cases sb : IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r')
    · -- Sendable: out whole.
      have b1t : b1 = true := hiff.mpr sb
      obtain ⟨o40, sender, total⟩ := sendable4_facts sb
      obtain ⟨h, hh, hsrc, hdst, hproto, htos, hhop, hdf, -, -, hlen, hopts⟩ :=
        head_of4_spec bytes inst laws s r' hin dst hd' 0#u16 0#u32
      have ropt : (send bytes r').options = octets (h.options.val.take h.options_len.val) := by
        rw [hopts, heldO.symm, List.take_of_length_le o40]
      have rttl : (send bytes r').hopLimit.getD m.ttl = h.hop_limit.val := by
        rw [hhop, rel.ttl]; simp only [send]; cases r'.hop_limit <;> rfl
      obtain ⟨t, s', P, run, cfg, handles, emits, ident, out⟩ :=
        transmit4_spec bytes inst laws s m rel h r'.payload hin.2 src dst (by rw [hsrc, hs'])
          (by rw [hdst, hd']) hlen (send bytes r')
          (by simp [send, hs', addr]) (by simp [send, hd', addr]) (by rw [htos]; rfl)
          (by rw [hproto]; rfl) (by rw [dfs, hdf, df']) rttl ropt sender rfl total
          (fun e => by rw [hdf, df'] at e; cases e)
      refine ⟨t, s', hc, ?_, cfg, handles, ?_⟩
      · unfold send.Ip.send
        rw [hu]; simp only [decide_eq_false big, bind_ok, Bool.false_eq_true, ↓reduceIte]
        simp [hs', hd', he, hb1, b1t, df', hh, run]
      · by_cases taken : t = true
        · rw [ite_yes taken] at out ⊢
          obtain ⟨hop, routes, nh, fits, rel', -⟩ := out
          exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.send4 m _ P hop routes sb emits
            (.inl (by rw [emits.2.2.2.2.2.1, dfs])) nh) fits, rel'⟩
        · rw [ite_no taken] at out ⊢
          obtain ⟨same, none⟩ := out
          refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
          rcases IpSpec.admitted_send4_df v4 dfs adm with ⟨-, P', hop, rs, e', nh', rfl, fits⟩ |
            ⟨nsb, -⟩
          · exact none P' hop rs e' nh' fits
          · exact nsb sb
    · -- Not sendable: refused, when the refusal fits.
      have b1f : b1 = false := by
        cases hb : b1
        · rfl
        · exact absurd (hiff.mp hb) sb
      obtain ⟨b2, hb2, -⟩ := sendable4_set bytes inst laws s m rel r' hin src dst hs' hd' 65535#u64
      obtain ⟨c, hch, hcv⟩ := output_charge bytes laws (.Refused r') hin small
      obtain ⟨t, s', run, cfg, handles, out⟩ := emit_spec bytes inst s m rel (.Refused r') c hch
        hcv (by omega) hin trivial
      refine ⟨t, s', hc, ?_, cfg, handles, ?_⟩
      · unfold send.Ip.send
        rw [hu]; simp only [decide_eq_false big, bind_ok, Bool.false_eq_true, ↓reduceIte]
        simp [hs', hd', he, hb1, b1f, df', hb2, run]
      · by_cases taken : t = true
        · rw [ite_yes taken] at out ⊢
          obtain ⟨fits, rel'⟩ := out
          exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.refuse m _ ⟨sb, not6⟩
            (fun f => absurd f.2.1 (by rw [dfs]; simp))
            (fun f => absurd f.1 (by rw [v4]; simp))) fits, rel'⟩
        · rw [ite_no taken] at out ⊢
          obtain ⟨same, nofit⟩ := out
          refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
          rcases IpSpec.admitted_send4_df v4 dfs adm with ⟨ok, -⟩ | ⟨-, rfl, fits⟩
          · exact sb ok
          · exact nofit fits


end Send4

end IpRust

#print axioms IpSpec.admitted_send4_df
#print axioms IpRust.sendable4_facts
#print axioms IpRust.send4_df_refines
