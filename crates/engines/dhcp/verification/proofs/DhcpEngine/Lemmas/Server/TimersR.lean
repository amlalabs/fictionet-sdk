import DhcpEngine.Lemmas.Server.Grant.Max

/-! # "The server SHOULD return T1 and T2" on an offer or acknowledgement

`timers_returned`: a DHCPOFFER or a DHCPACK to a DHCPREQUEST that carries
the timers `choose_timers` picked from `select::timer`'s candidates (a
choice that meets `ServerTimesMust` and that no other such choice outranks,
`ChosenOk`), the server's computed candidates present, meets
`Dhcp.TimersReturned` (RFC 2131 §4.4.5 under the MUSTs): no reply that
differs from it only in its unrequested timers and in content the server
may leave out, and that meets every MUST, carries an unrequested timer it
does not while keeping those it carries. Such a reply's timers are values
the candidates allow (`alt_timer`: a selected value, or any duration when
the server picks the timer), and they meet `ServerTimesMust` with the same
lease; carrying one more unrequested timer would rank above the chosen
values, which nothing does.

`want_eq`: `ServerConfig.SelectOk` names one selection, `wantOf`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerTimes DhcpServerChoose DhcpServerComputed DhcpServerTimerPick
    DhcpServerRecv
  DhcpServerGrantParams DhcpServerChoice

namespace DhcpServerTimersR

/-- `ServerConfig.SelectOk` names one selection: `wantOf`. -/
theorem want_eq (c : server.config.Config) (B : Option Dhcp.Binding) (net : Dhcp.IPv4)
    (m : Dhcp.Message) (want : UInt8 → Option Dhcp.Bytes)
    (h : (specCfg c).SelectOk B net m want) : want = wantOf c B net m := by
  funext t
  have ht := h t
  unfold Dhcp.ServerConfig.choices at ht
  unfold wantOf
  split at ht <;> simp_all

/-- Every duration the wire reads is one a translated duration the wire
carries as itself means. -/
theorem dur_word (w : UInt32) : ∃ d, Wire d ∧ durOf d = Dhcp.Duration.ofWord w := by
  by_cases hw : w = 0xFFFFFFFF
  · refine ⟨.Infinity, trivial, ?_⟩
    simp [Dhcp.Duration.ofWord, hw, durOf]
  · have h1 : w.toNat < 4294967296 := w.toBitVec.isLt
    have h2 : w.toNat ≠ 4294967295 := fun he => hw (UInt32.toNat_inj.mp (by rw [he]; rfl))
    refine ⟨.Seconds ⟨w.toBitVec⟩, ?_, ?_⟩
    · show w.toNat < 4294967295
      omega
    · simp only [Dhcp.Duration.ofWord, hw, ↓reduceIte, durOf]
      rfl

/-- A timer of a reply `m'` the candidate `a` of a timer the client did not
request allows: none, the selected value, or (when no rule selects one) any
duration, which the server may pick since its computed candidate is
present. -/
theorem alt_timer (want : UInt8 → Option Dhcp.Bytes) (m' : Dhcp.Message) (code : UInt8)
    (hk : Dhcp.kindOf code = some .duration) (a : server.select.Timer) (t : Option Duration)
    (hta : TimerOk (want code) false t a) (ht : t.isSome = true)
    (hlen : ∀ v, m'.opts code = some v → v.length = 4)
    (hsel : ∀ w, want code = some w → m'.opts code = some w ∨ m'.opts code = none) :
    ∃ v, Adm a v ∧ m'.durationOpt code = v.map durOf ∧ v.isSome = m'.has code := by
  cases ho : m'.opts code with
  | none =>
    exact ⟨none, trivial, durOpt_none m' code ho, by simp [Dhcp.Message.has, ho]⟩
  | some x =>
    cases hw : want code with
    | some w =>
      rcases hsel w hw with he | he <;> rw [ho] at he
      · rw [Option.some.injEq] at he
        subst he
        have hs := hta.sel_of x hw (hlen x ho)
        obtain ⟨d, hv, hwd⟩ := hta.sel hs
        rw [hw, Option.some.injEq] at hwd
        subst hwd
        refine ⟨some d, Or.inl ⟨hs, hv⟩, ?_, by simp [Dhcp.Message.has, ho]⟩
        rw [durOpt_of m' code d hk ho (hta.wire d hv)]
        rfl
      · cases he
    | none =>
      have hs : a.selected = false := by
        cases hsa : a.selected
        · rfl
        · obtain ⟨d, -, hwd⟩ := hta.sel hsa
          rw [hw] at hwd
          cases hwd
      have hval : a.value = t := by
        rw [hta.unsel hs, hw]
        simp
      have hx4 := hlen x ho
      obtain ⟨d, hwd, hdd⟩ := dur_word (Dhcp.word32 x 0)
      refine ⟨some d, Or.inr ⟨by simp [freeB, hs, hval, ht], hwd⟩, ?_, by
        simp [Dhcp.Message.has, ho]⟩
      simp [Dhcp.Message.durationOpt, Dhcp.Message.value, ho, hk, Dhcp.Kind.decode,
        Dhcp.Kind.lengthOk, hx4, hdd]

/-- The rank of carrying more of the timers the client did not request,
the requested ones as they are, is higher. -/
theorem rank_more (a b : server.select.Timer) (p1 p2 q1 q2 : Bool)
    (h1 : a.requested = true → p1 = q1) (h2 : b.requested = true → p2 = q2)
    (h1' : a.requested = false → q1 = true → p1 = true)
    (h2' : b.requested = false → q2 = true → p2 = true)
    (hmore : (a.requested = false ∧ p1 = true ∧ q1 = false) ∨
      (b.requested = false ∧ p2 = true ∧ q2 = false)) :
    rankN a b q1 q2 < rankN a b p1 p2 := by
  revert h1 h2 h1' h2' hmore
  unfold rankN
  generalize a.requested = ra
  generalize b.requested = rb
  generalize a.selected = sa
  generalize b.selected = sb
  cases ra <;> cases rb <;> cases sa <;> cases sb <;> cases p1 <;> cases p2 <;> cases q1 <;>
    cases q2 <;> decide

/-- `TimersReturned` of an offer or acknowledgement whose timers
`choose_timers` picked. -/
theorem timers_returned (self : Dhcp.IPv4 → Prop) (want : UInt8 → Option Dhcp.Bytes)
    (s : Dhcp.ServerSend) (hs : (∃ q, s = .offer q) ∨ (∃ q, s = .ackRequest q))
    (mm : Dhcp.Message) (lease : Duration) (a b : server.select.Timer) (u1 u2 : Option Duration)
    (t1 t2 : Option Duration)
    (h58 : mm.opts 58 = u1.map durBytes)
    (h59 : mm.opts 59 = u2.map durBytes)
    (hta : TimerOk (want 58) (s.req.requests 58) t1 a)
    (htb : TimerOk (want 59) (s.req.requests 59) t2 b)
    (ht1 : t1.isSome = true) (ht2 : t2.isSome = true)
    (hu1 : Adm a u1) (hu2 : Adm b u2)
    (h51 : mm.durationOpt 51 = some (durOf lease))
    (hbest : ∀ v1 v2, Adm a v1 → Adm b v2 → timesB lease v1 v2 = true →
      rankN a b v1.isSome v2.isSome ≤ rankN a b u1.isSome u2.isSome) :
    Dhcp.TimersReturned self want s mm := by
  intro m' b' _ _ _ hreq hother _ hconf _ htimes hparams _ _ _ hsup c hc hcq hhas
  have hcl2 : ∀ code w, Dhcp.isConfigParam code = true → want code = some w →
      m'.opts code = some w ∨ m'.opts code = none := by
    rcases hs with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> exact hparams.2.1
  -- the lease time is kept: Table 3 makes it a MUST
  have hr51 := rule51 s hs
  have h51' : m'.opts 51 = mm.opts 51 := by
    rcases hother 51 (by decide) (by decide) with h | ⟨-, h, -⟩
    · exact h
    · rw [hr51] at h; cases h
  have hd51 : m'.durationOpt 51 = some (durOf lease) := by
    rw [← h51]; simp [Dhcp.Message.durationOpt, Dhcp.Message.value, h51']
  -- a timer of `m'` as a value the candidate allows
  have hm58 : mm.has 58 = u1.isSome := by simp [Dhcp.Message.has, h58]
  have hm59 : mm.has 59 = u2.isSome := by simp [Dhcp.Message.has, h59]
  have hd58 := dur_alt mm 58 a u1 rfl hta.wire hu1 h58
  have hd59 := dur_alt mm 59 b u2 rfl htb.wire hu2 h59
  have alt : ∀ (code : UInt8) (x : server.select.Timer) (t : Option Duration)
      (u : Option Duration), (code = 58 ∨ code = 59) → Dhcp.kindOf code = some .duration →
      TimerOk (want code) (s.req.requests code) t x → t.isSome = true → Adm x u →
      mm.opts code = u.map durBytes → mm.durationOpt code = u.map durOf →
      ∃ v, Adm x v ∧ m'.durationOpt code = v.map durOf ∧ v.isSome = m'.has code ∧
        (s.req.requests code = true → v.isSome = u.isSome) := by
    intro code x t u hc hk hx htx hu hmo hmd
    cases hq : s.req.requests code with
    | true =>
      have he := hreq code hc hq
      refine ⟨u, hu, ?_, ⟨?_, fun _ => rfl⟩⟩
      · rw [← hmd]; simp [Dhcp.Message.durationOpt, Dhcp.Message.value, he]
      · simp [Dhcp.Message.has, he, hmo]
    | false =>
      rw [hq] at hx
      obtain ⟨v, hv, hvd, hvh⟩ := alt_timer want m' code hk x t hx htx
        (conf_timer b' m' hconf code hc)
        (fun w hw => hcl2 code w (by rcases hc with rfl | rfl <;> decide) hw)
      exact ⟨v, hv, hvd, ⟨hvh, fun h => by cases h⟩⟩
  obtain ⟨v1, hv1, hvd1, ⟨hvh1, hvr1⟩⟩ := alt 58 a t1 u1 (Or.inl rfl) rfl hta ht1 hu1 h58 hd58
  obtain ⟨v2, hv2, hvd2, ⟨hvh2, hvr2⟩⟩ := alt 59 b t2 u2 (Or.inr rfl) rfl htb ht2 hu2 h59 hd59
  have hfit := (times_iff m' lease v1 v2 hd51 hvd1 hvd2).1 htimes
  have hle := hbest v1 v2 hv1 hv2 hfit
  -- one more unrequested timer would rank higher
  by_contra hno
  have hra := hta.requested
  have hrb := htb.requested
  have hlt : rankN a b u1.isSome u2.isSome < rankN a b v1.isSome v2.isSome := by
    apply rank_more a b
    · intro h; rw [hra] at h; exact hvr1 h
    · intro h; rw [hrb] at h; exact hvr2 h
    · intro h hq
      rw [hra] at h
      rw [hvh1]
      exact hsup 58 (Or.inl rfl) h (by rw [hm58]; exact hq)
    · intro h hq
      rw [hrb] at h
      rw [hvh2]
      exact hsup 59 (Or.inr rfl) h (by rw [hm59]; exact hq)
    · rcases hc with rfl | rfl
      · left
        refine ⟨by rw [hra]; exact hcq, by rw [hvh1]; exact hhas, ?_⟩
        rw [← hm58]
        simpa using hno
      · right
        refine ⟨by rw [hrb]; exact hcq, by rw [hvh2]; exact hhas, ?_⟩
        rw [← hm59]
        simpa using hno
  omega

end DhcpServerTimersR
