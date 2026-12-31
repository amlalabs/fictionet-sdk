import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::request`, the one place proofs read it

`request request interface out`: the answer to a DHCPREQUEST (RFC 2131
section 4.3.2). Silent for a client identifier longer than the server
keeps, or an option 54 that is not an address; a request naming another
server (`own_address`) lets the client's held offers go (`forget_offer`).
Otherwise (`TailRun`): the client's pool (`net_of`, `pool_of`), the form
of the request (`request_kind`) and its client (`identified`); a DHCPACK
when the form allows it (`may_acknowledge`) and one can be given
(`acknowledge`), else a DHCPNAK when the client's notion is wrong
(`should_nak`, `nak`), else silence.

Form: branching. `RequestRun` has one constructor per outcome of the
server identifier test (five); `TailRun` one per outcome before the form's
test (three) and `asked`, whose `TailRest` has one per outcome after it
(five). `request_effect` is the iff. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The answers a DHCPREQUEST reads before the form's test: the address
`net_of` gives, the client's pool `p`, the form `k`, and a client named. -/
structure TailAsk (config : server.config.Config)
    (r : server.request.Request) (iface : U32)
    (p : Usize) (k : server.receive.RequestKind) : Prop where
  net : ∃ i, server.receive.net_of r iface = ok i ∧
    server.config.pool_of config.pools i = ok (some p)
  kind : server.receive.request_kind r = ok (some k)
  identified : server.request.Request.identified r = ok true

/-- What a DHCPREQUEST of form `k` on pool `p` gets, one constructor per
outcome: a DHCPACK when the form allows it and `acknowledge` gives one,
else a DHCPNAK when the client's notion is wrong, else silence. -/
inductive TailRest (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (key : server.Key) (p : Usize)
    (k : server.receive.RequestKind) (out : Slice U8) :
    server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8 → Prop
  /-- The form allows a DHCPACK and `acknowledge` answers. -/
  | acked {oc : server.Outcome} {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su} {out1 : Slice U8}
      (may : server.acknowledge.State.may_acknowledge inst s config p key k = ok true)
      (ack : server.acknowledge.State.acknowledge inst s config r p key k out = ok
          (some oc, s1, out1)) :
      TailRest inst s config r key p k out (oc, s1, out1)
  /-- The form allows a DHCPACK, none is given, and the client's notion is
  wrong: the DHCPNAK `nak` gives. -/
  | unacked_nak {oc : server.Outcome} {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {out1 out2 : Slice U8}
      (may : server.acknowledge.State.may_acknowledge inst s config p key k = ok true)
      (ack : server.acknowledge.State.acknowledge inst s config r p key k out = ok (none, s1, out1))
      (wrong : server.acknowledge.State.should_nak inst s1 config p key k = ok true)
      (nak : server.acknowledge.State.nak inst s1 config r p out1 = ok (oc, out2)) :
      TailRest inst s config r key p k out (oc, s1, out2)
  /-- The form allows a DHCPACK, none is given, the client's notion is not
  wrong: silent. -/
  | unacked_silent {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su} {out1 : Slice U8}
      (may : server.acknowledge.State.may_acknowledge inst s config p key k = ok true)
      (ack : server.acknowledge.State.acknowledge inst s config r p key k out = ok (none, s1, out1))
      (wrong : server.acknowledge.State.should_nak inst s1 config p key k = ok false) :
      TailRest inst s config r key p k out (.Silent, s1, out1)
  /-- The form allows no DHCPACK, the client's notion is wrong: the DHCPNAK
  `nak` gives. -/
  | nak {oc : server.Outcome} {out1 : Slice U8}
      (may : server.acknowledge.State.may_acknowledge inst s config p key k = ok false)
      (wrong : server.acknowledge.State.should_nak inst s config p key k = ok true)
      (nak : server.acknowledge.State.nak inst s config r p out = ok (oc, out1)) :
      TailRest inst s config r key p k out (oc, s, out1)
  /-- The form allows no DHCPACK, the client's notion is not wrong:
  silent. -/
  | silent
      (may : server.acknowledge.State.may_acknowledge inst s config p key k = ok false)
      (wrong : server.acknowledge.State.should_nak inst s config p key k = ok false) :
      TailRest inst s config r key p k out (.Silent, s, out)

/-- A run of `request` past the server identifier test, one constructor
per outcome before the form's test and `asked` past it. -/
inductive TailRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (key : server.Key) (out : Slice U8) :
    server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8 → Prop
  /-- No pool for the client: silent. -/
  | no_pool {i : U32}
      (net : server.receive.net_of r iface = ok i)
      (pool : server.config.pool_of config.pools i = ok none) :
      TailRun inst s config r iface key out (.Silent, s, out)
  /-- No form of a DHCPREQUEST: silent. -/
  | no_kind {i : U32} {p : Usize}
      (net : server.receive.net_of r iface = ok i)
      (pool : server.config.pool_of config.pools i = ok (some p))
      (kind : server.receive.request_kind r = ok none) :
      TailRun inst s config r iface key out (.Silent, s, out)
  /-- No client named: silent. -/
  | unidentified {i : U32} {p : Usize} {k : server.receive.RequestKind}
      (net : server.receive.net_of r iface = ok i)
      (pool : server.config.pool_of config.pools i = ok (some p))
      (kind : server.receive.request_kind r = ok (some k))
      (identified : server.request.Request.identified r = ok false) :
      TailRun inst s config r iface key out (.Silent, s, out)
  /-- A pool, a form and a client: what `TailRest` gives. -/
  | asked {p : Usize} {k : server.receive.RequestKind}
      {res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8}
      (ask : TailAsk config r iface p k)
      (rest : TailRest inst s config r key p k out res) :
      TailRun inst s config r iface key out res

/-- A run of `request`, one constructor per outcome of the server
identifier test. -/
inductive RequestRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (out : Slice U8) :
    server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8 → Prop
  /-- A client identifier longer than the server keeps: silent. -/
  | long (long : r.client_id.length > config.rules.client_id_bytes) :
      RequestRun inst s config r iface out (.Silent, s, out)
  /-- Option 54 is not an address: silent. -/
  | invalid {j : Slice U8} {key : server.Key}
      (short : ¬ r.client_id.length > config.rules.client_id_bytes)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (key_ : server.request.Request.key r j = ok key)
      (sid : r.server_id = .Invalid) :
      RequestRun inst s config r iface out (.Silent, s, out)
  /-- Option 54 names another server: silent, the client's held offers let
  go. -/
  | declined {j : Slice U8} {key : server.Key} {c : U32}
      {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (short : ¬ r.client_id.length > config.rules.client_id_bytes)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (key_ : server.request.Request.key r j = ok key)
      (sid : r.server_id = .Valid c)
      (own : server.config.own_address config.pools c = ok false)
      (forget : server.acknowledge.State.forget_offer inst s config key = ok s1) :
      RequestRun inst s config r iface out (.Silent, s1, out)
  /-- No option 54: the rest of the request. -/
  | absent {j : Slice U8} {key : server.Key}
      {res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8}
      (short : ¬ r.client_id.length > config.rules.client_id_bytes)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (key_ : server.request.Request.key r j = ok key)
      (sid : r.server_id = .Absent)
      (tail : TailRun inst s config r iface key out res) :
      RequestRun inst s config r iface out res
  /-- Option 54 names this server: the rest of the request. -/
  | chosen {j : Slice U8} {key : server.Key} {c : U32}
      {res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8}
      (short : ¬ r.client_id.length > config.rules.client_id_bytes)
      (joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
      (key_ : server.request.Request.key r j = ok key)
      (sid : r.server_id = .Valid c)
      (own : server.config.own_address config.pools c = ok true)
      (tail : TailRun inst s config r iface key out res) :
      RequestRun inst s config r iface out res

set_option hygiene false in
/-- The walk from `h`, a run of the part of `request` after the server
identifier test, to its `TailRun`. -/
local macro "tail_to_run" : tactic => `(tactic| (
  obtain ⟨i, hi, h⟩ := bind_ok_iff.1 h
  obtain ⟨po, hpo, h⟩ := bind_ok_iff.1 h
  cases po with
  | none => cases ok_inj h; exact .no_pool hi hpo
  | some p =>
  simp only [uncurry_apply_pair] at h
  obtain ⟨ko, hko, h⟩ := bind_ok_iff.1 h
  cases ko with
  | none => cases ok_inj h; exact .no_kind hi hpo hko
  | some k =>
  simp only [uncurry_apply_pair] at h
  obtain ⟨bi, hbi, h⟩ := bind_ok_iff.1 h
  cases bi with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h; exact .unidentified hi hpo hko hbi
  | true =>
  simp only [uncurry_apply_pair, ↓reduceIte] at h
  refine .asked (⟨⟨i, hi, hpo⟩, hko, hbi⟩ : TailAsk config r iface p k) ?_
  obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
  cases b with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨w, hw, h⟩ := bind_ok_iff.1 h
    cases w with
    | false =>
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h; exact .silent hb hw
    | true =>
      simp only [uncurry_apply_pair, ↓reduceIte] at h
      obtain ⟨⟨oc, out1⟩, hn, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .nak hb hw hn
  | true =>
  simp only [uncurry_apply_pair, ↓reduceIte] at h
  obtain ⟨⟨o2, s1, out1⟩, ha, h⟩ := bind_ok_iff.1 h
  cases o2 with
  | some oc => cases ok_inj h; exact .acked hb ha
  | none =>
  simp only [uncurry_apply_pair] at h
  obtain ⟨w, hw, h⟩ := bind_ok_iff.1 h
  cases w with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h; exact .unacked_silent hb ha hw
  | true =>
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨⟨oc, out2⟩, hn, h⟩ := bind_ok_iff.1 h
    cases ok_inj h; exact .unacked_nak hb ha hw hn))

set_option hygiene false in
/-- The goal of `request_of_run` past the server identifier test, from
`ht`, its `TailRun`. -/
local macro "tail_of_run" : tactic => `(tactic| (
  cases ht with
  | no_pool hi hpo => simp only [uncurry_apply_pair, hi, bind_ok, hpo]
  | no_kind hi hpo hko => simp only [uncurry_apply_pair, hi, bind_ok, hpo, hko]
  | unidentified hi hpo hko hbi =>
    simp only [uncurry_apply_pair, hi, bind_ok, hpo, hko, hbi, Bool.false_eq_true, ↓reduceIte]
  | asked q hrest =>
    obtain ⟨⟨i, hi, hpo⟩, hko, hbi⟩ := q
    simp only [uncurry_apply_pair, hi, bind_ok, hpo, hko, hbi, ↓reduceIte]
    cases hrest with
    | acked hb ha => simp only [uncurry_apply_pair, hb, bind_ok, ↓reduceIte, ha]
    | unacked_nak hb ha hw hn =>
      simp only [uncurry_apply_pair, hb, bind_ok, ↓reduceIte, ha, hw, hn]
    | unacked_silent hb ha hw =>
      simp only [uncurry_apply_pair, hb, bind_ok, ↓reduceIte, ha, hw, Bool.false_eq_true]
    | nak hb hw hn =>
      simp only [uncurry_apply_pair, hb, bind_ok, ↓reduceIte, hw, hn, Bool.false_eq_true]
    | silent hb hw =>
      simp only [uncurry_apply_pair, hb, bind_ok, ↓reduceIte, hw, Bool.false_eq_true]))

theorem request_to_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (out : Slice U8)
    (res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (h : server.acknowledge.State.request inst s config r iface out = ok res) :
    RequestRun inst s config r iface out res := by
  unfold server.acknowledge.State.request at h
  by_cases hl : r.client_id.length > config.rules.client_id_bytes
  · simp only [uncurry_apply_pair, hl, ↓reduceIte] at h
    cases ok_inj h; exact .long hl
  simp only [uncurry_apply_pair, hl, ↓reduceIte] at h
  obtain ⟨j, hj, h⟩ := bind_ok_iff.1 h
  obtain ⟨key, hk, h⟩ := bind_ok_iff.1 h
  cases hs : r.server_id
  case' Absent =>
    rw [hs] at h
    simp only [uncurry_apply_pair] at h
    refine .absent hl hj hk hs ?_
  case Invalid =>
    rw [hs] at h
    simp only [uncurry_apply_pair] at h
    cases ok_inj h; exact .invalid hl hj hk hs
  case' Valid c =>
    rw [hs] at h
    simp only [uncurry_apply_pair] at h
    obtain ⟨ob, hob, h⟩ := bind_ok_iff.1 h
    cases ob
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .declined hl hj hk hs hob hs1
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    refine .chosen hl hj hk hs hob ?_
  all_goals tail_to_run

theorem request_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (out : Slice U8)
    (res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (hr : RequestRun inst s config r iface out res) :
    server.acknowledge.State.request inst s config r iface out = ok res := by
  unfold server.acknowledge.State.request
  cases hr with
  | long hl => simp only [uncurry_apply_pair, hl, ↓reduceIte]
  | invalid hl hj hk hs => simp only [uncurry_apply_pair, hl, ↓reduceIte, hj, bind_ok, hk, hs]
  | declined hl hj hk hs ho hf =>
    simp only [uncurry_apply_pair, hl, ↓reduceIte, hj, bind_ok, hk, hs, ho, Bool.false_eq_true, hf]
  | absent hl hj hk hs ht =>
    simp only [uncurry_apply_pair, hl, ↓reduceIte, hj, bind_ok, hk, hs]
    tail_of_run
  | chosen hl hj hk hs ho ht =>
    simp only [uncurry_apply_pair, hl, ↓reduceIte, hj, bind_ok, hk, hs, ho]
    tail_of_run

/-- The effect lemma of `acknowledge::State::request`. -/
theorem request_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (out : Slice U8)
    (res : server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8) :
    server.acknowledge.State.request inst s config r iface out = ok res ↔
      RequestRun inst s config r iface out res :=
  ⟨request_to_run inst s config r iface out res, request_of_run inst s config r iface out res⟩

end DhcpServerAck
