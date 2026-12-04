import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Server.Sound

/-! # DHCPINFORM (RFC 2131 sections 3.4 and 4.3.5)

`Server::inform` (`engines/dhcp/src/server/notice.rs`) is silent when the
request's 'ciaddr' is 0 or lies on no pool, and otherwise answers with
`parameters_only` over the pool of 'ciaddr'. `inform_contract` proves
`InformContract` from `InformReplyContract` alone: the state is unchanged,
every reply meets `ServerReplyOk`, and each silence is one the `.inform`
case of `Dhcp.ServerStep` allows, because no reply meets every rule:

* 'ciaddr' 0: `ReplyDestOk` sends a DHCPACK to a DHCPINFORM only to a
  nonzero 'ciaddr' (`no_ack_inform_ciaddr_zero`).
* 'ciaddr' on no pool: the reply's server identifier must be reachable from
  the subnet of 'ciaddr', and no pool's subnet number is 'ciaddr'
  (`no_ack_inform_no_pool`).
* a client identifier that does not decode as one: the reply must carry it
  unaltered, and a conforming reply carries only values that decode
  (`no_ack_inform_bad_client_id`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep

namespace DhcpServerInform

variable {M B O D J : Type}

/-! ## Addresses -/

theorem ip_toBitVec (x : U32) : (ip x).toBitVec = x.bv :=
  DhcpEngineValues.u32_ofNat_toBitVec x

theorem ip_and (x y : U32) : ip (x &&& y) = ip x &&& ip y := by
  apply UInt32.toBitVec_inj.mp
  rw [UInt32.toBitVec_and, ip_toBitVec, ip_toBitVec, ip_toBitVec]
  rfl

theorem ip_inj {x y : U32} (h : ip x = ip y) : x = y := by
  have hx := DhcpEngineValues.u32_ofNat_toNat x
  have hy := DhcpEngineValues.u32_ofNat_toNat y
  unfold ip at h
  rw [h] at hx
  exact (DhcpEngineValues.u32_eq_iff x y).mpr (hx.symm.trans hy)

theorem ip_beq (x y : U32) : (ip x == ip y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : ip x ≠ ip y := fun e => h (ip_inj e)
    simp [h, hne]

theorem ip_eq_zero {x : U32} : ip x = 0 ↔ x = 0#u32 := by
  constructor
  · intro h
    apply ip_inj
    rw [h]
    rfl
  · rintro rfl
    rfl

/-! ## Pools -/

/-- Whether the subnet of pool `p` holds `a` (`config::on_pool`). -/
def holds (p : server.config.Pool) (a : Dhcp.IPv4) : Bool := (a &&& ip p.mask) == ip p.network

theorem on_pool_spec (p : server.config.Pool) (a : U32) :
    server.config.on_pool p a = ok (holds p (ip a)) := by
  unfold server.config.on_pool holds
  rw [← ip_and, ip_beq]
  simp only [lift, bind_ok]

private theorem index_pool (pools : Slice server.config.Pool) (i : Usize)
    (h : i.val < pools.val.length) : Slice.index_usize pools i = ok (pools.val[i.val]'h) := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

/-- `pool_of_loop` from row `i`: the first row at or after `i` whose subnet
holds `a`, none when there is none. -/
theorem pool_of_loop_spec (pools : Slice server.config.Pool) (a : U32) :
    ∀ k (i : Usize), pools.val.length - i.val = k →
      ∃ r, server.config.pool_of_loop pools a i = ok r ∧
        match r with
        | none => ∀ j (hj : j < pools.val.length), i.val ≤ j → holds pools.val[j] (ip a) = false
        | some j => i.val ≤ j.val ∧ ∃ hj : j.val < pools.val.length,
            holds pools.val[j.val] (ip a) = true ∧
            ∀ j' (hj' : j' < j.val), i.val ≤ j' →
              holds (pools.val[j']'(Nat.lt_trans hj' hj)) (ip a) = false := by
  intro k
  induction k with
  | zero =>
    intro i hk
    refine ⟨none, ?_, fun j hj hij => absurd hj (by omega)⟩
    rw [server.config.pool_of_loop]
    have hnot : ¬ (i < Slice.len pools) := by
      simp only [not_lt]
      scalar_tac
    simp only [hnot, ↓reduceIte]
  | succ k ih =>
    intro i hk
    have hlt : i.val < pools.val.length := by omega
    have hlt_u : i < Slice.len pools := by scalar_tac
    rw [server.config.pool_of_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [index_pool pools i hlt, bind_ok, on_pool_spec, bind_ok]
    cases hh : holds pools.val[i.val] (ip a)
    · obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hi2, bind_ok]
      obtain ⟨r, hr, hrs⟩ := ih i2 (by omega)
      refine ⟨r, hr, ?_⟩
      cases r with
      | none =>
        intro j hj hij
        by_cases he : j = i.val
        · subst he; exact hh
        · exact hrs j hj (by omega)
      | some j =>
        obtain ⟨hij, hj, hjt, hbefore⟩ := hrs
        refine ⟨by omega, hj, hjt, fun j' hj' hij' => ?_⟩
        by_cases he : j' = i.val
        · subst he; exact hh
        · exact hbefore j' hj' (by omega)
    · simp only [↓reduceIte]
      exact ⟨some i, rfl, le_refl _, ⟨hlt, hh, fun j' hj' hij' => absurd hj' (by omega)⟩⟩

/-- `config::pool_of`: the row `poolAt` finds. -/
theorem pool_of_spec (pools : Slice server.config.Pool) (a : U32) :
    ∃ r, server.config.pool_of pools a = ok r ∧
      match r with
      | none => poolAt pools.val (ip a) = none
      | some j => j.val < pools.val.length ∧ poolAt pools.val (ip a) = pools.val[j.val]? := by
  obtain ⟨r, hr, hrs⟩ := pool_of_loop_spec pools a _ 0#usize rfl
  refine ⟨r, hr, ?_⟩
  cases r with
  | none =>
    unfold poolAt
    rw [List.find?_eq_none]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have := hrs j hj (Nat.zero_le _)
    simpa [holds] using this
  | some j =>
    obtain ⟨-, hj, hjt, hbefore⟩ := hrs
    refine ⟨hj, ?_⟩
    unfold poolAt
    rw [List.getElem?_eq_getElem hj, List.find?_eq_some_iff_getElem]
    refine ⟨by simpa [holds] using hjt, j.val, hj, ⟨rfl, fun j' hj' => ?_⟩⟩
    have := hbefore j' hj' (Nat.zero_le _)
    simpa [holds] using this

/-- A pool `pool_sound` accepts has a subnet number inside its mask. -/
theorem pool_sound_masked (p : server.config.Pool) (h : server.config.pool_sound p = ok true) :
    p.network &&& p.mask = p.network := by
  unfold server.config.pool_sound at h
  obtain ⟨b, -, h⟩ := DhcpEncode.bind_eq_ok h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h
    by_contra hne
    simp [hne] at h

/-- `pools_sound_loop` from row `i`, when it answers true: `pool_sound`
accepts every row from `i`. -/
theorem pools_sound_loop_ok (pools : Slice server.config.Pool) :
    ∀ k (i : Usize), pools.val.length - i.val = k →
      server.config.pools_sound_loop pools i = ok true →
      ∀ j (hj : j < pools.val.length), i.val ≤ j →
        server.config.pool_sound pools.val[j] = ok true := by
  intro k
  induction k with
  | zero =>
    intro i hk _ j hj hij
    omega
  | succ k ih =>
    intro i hk h j hj hij
    have hlt : i.val < pools.val.length := by omega
    have hlt_u : i < Slice.len pools := by scalar_tac
    rw [server.config.pools_sound_loop] at h
    simp only [hlt_u, ↓reduceIte] at h
    rw [index_pool pools i hlt, bind_ok] at h
    obtain ⟨b, hp, h⟩ := DhcpEncode.bind_eq_ok h
    cases b with
    | false => simp at h
    | true =>
      by_cases he : j = i.val
      · subst he; exact hp
      simp only [↓reduceIte] at h
      obtain ⟨c, -, h⟩ := DhcpEncode.bind_eq_ok h
      cases c with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b2, -, h⟩ := DhcpEncode.bind_eq_ok h
        cases b2
        case true => simp at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i2, hi2, h⟩ := DhcpEncode.bind_eq_ok h
        obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        rw [hi3] at hi2
        have he2 : i3 = i2 := Result.ok_injective hi2
        subst he2
        have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
        exact ih i3 (by omega) h j hj (by omega)

/-- In a configuration `sound` accepts, every pool's subnet number is inside
its mask. -/
theorem sound_masked (c : server.config.Config) (h : server.config.sound c = ok true) :
    ∀ p ∈ c.pools.val, ip p.network &&& ip p.mask = ip p.network := by
  have hpools : server.config.pools_sound c.pools = ok true := by
    unfold server.config.sound at h
    obtain ⟨b, hp, h⟩ := DhcpEncode.bind_eq_ok h
    cases b with
    | true => exact hp
    | false => simp at h
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hs := pools_sound_loop_ok c.pools _ 0#usize rfl hpools j hj (Nat.zero_le _)
  rw [← ip_and, pool_sound_masked _ hs]

/-! ## The method -/

/-- What `Server::inform` does: silent on 'ciaddr' 0, silent when no pool
holds 'ciaddr', refused for a client identifier longer than
`client_id_bytes_max`, else `parameters_only` over that pool (with the
client's key), silent when it writes no reply. -/
theorem inform_cases (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) (r : server.request.Request) (out : Slice U8)
    (o : server.Outcome) (out' : Slice U8)
    (h : server.notice.Server.inform inst s r out = ok (o, out')) :
    (r.header.ciaddr = 0#u32 ∧ o = .Silent) ∨
    (r.header.ciaddr ≠ 0#u32 ∧ poolAt s.config.pools.val (ip r.header.ciaddr) = none ∧
      o = .Silent) ∨
    (r.header.ciaddr ≠ 0#u32 ∧
      s.config.client_id_bytes_max.val < r.client_id.length.val ∧ o = .Refused) ∨
    (r.header.ciaddr ≠ 0#u32 ∧ r.client_id.length.val ≤ s.config.client_id_bytes_max.val ∧
      ∃ (p : Usize) (j : Slice U8) (k : server.Key) (res : Option (Usize × server.Dest)),
      p.val < s.config.pools.val.length ∧
      poolAt s.config.pools.val (ip r.header.ciaddr) = s.config.pools.val[p.val]? ∧
      inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.arenas.joined = ok j ∧
      server.request.Request.key r j = ok k ∧
      server.receive.parameters_only s.config r j p k server.Params.EMPTY out = ok (res, out') ∧
      o = match res with
        | none => .Silent
        | some (len, dest) => .Reply len dest) := by
  unfold server.notice.Server.inform at h
  by_cases hz : r.header.ciaddr = 0#u32
  · left
    simp only [hz, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨hz, h.1.symm⟩
  right
  simp only [hz, ↓reduceIte] at h
  obtain ⟨po, hpo, hspec⟩ := pool_of_spec s.config.pools r.header.ciaddr
  rw [hpo, bind_ok] at h
  cases po with
  | none =>
    left
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨hz, hspec, h.1.symm⟩
  | some p =>
    right
    obtain ⟨hp, hpa⟩ := hspec
    simp only at h
    by_cases hlong : r.client_id.length > s.config.client_id_bytes_max
    · left
      simp only [hlong, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      exact ⟨hz, hlong, h.1.symm⟩
    right
    simp only [hlong, ↓reduceIte] at h
    have hle : r.client_id.length.val ≤ s.config.client_id_bytes_max.val := by
      have : ¬ s.config.client_id_bytes_max.val < r.client_id.length.val := hlong
      omega
    obtain ⟨j, hj, h⟩ := DhcpEncode.bind_eq_ok h
    obtain ⟨k, hk, h⟩ := DhcpEncode.bind_eq_ok h
    obtain ⟨v, hq, h⟩ := DhcpEncode.bind_eq_ok h
    obtain ⟨res, out1⟩ := v
    refine ⟨hz, hle, p, ⟨j, k, res, ⟨hp, hpa, hj, ⟨hk, ?_⟩⟩⟩⟩
    cases res with
    | none =>
      change ok (server.Outcome.Silent, out1) = ok (o, out') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hq, rfl⟩
    | some ld =>
      obtain ⟨len, dest⟩ := ld
      change ok (server.Outcome.Reply len dest, out1) = ok (o, out') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hq, rfl⟩

/-! ## No reply meets every rule -/

/-- RFC 2131 section 4.3.5 and RFC 1122 section 3.2.1.3: a DHCPACK to a
DHCPINFORM goes to its 'ciaddr', so there is none to a 'ciaddr' of 0. -/
theorem no_ack_inform_ciaddr_zero (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (req : Dhcp.Message) (h : req.ciaddr = 0) :
    ¬ ∃ x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest,
      x.1 = .ackInform req ∧ Dhcp.ServerReplyOk self cfg rx db req x := by
  rintro ⟨⟨s, m, b, d⟩, hx, hok⟩
  dsimp only at hx
  subst hx
  unfold Dhcp.ServerReplyOk at hok
  obtain ⟨-, hd, -⟩ := hok
  exact hd.1 h

/-- RFC 2131 section 4.1: the reply's server identifier is an address of
the server reachable from the client's subnet, which for a DHCPINFORM is
the subnet of 'ciaddr' (sections 3.4 and 4.3.5). When no pool holds
'ciaddr', no pool's subnet number is 'ciaddr', so no address is
reachable. -/
theorem no_ack_inform_no_pool (config : server.config.Config)
    (hmask : ∀ p ∈ config.pools.val, ip p.network &&& ip p.mask = ip p.network)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (req : Dhcp.Message)
    (hty : req.msgType = some .inform) (hci : req.ciaddr ≠ 0)
    (hpool : poolAt config.pools.val req.ciaddr = none) :
    ¬ ∃ x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest,
      x.1 = .ackInform req ∧ Dhcp.ServerReplyOk (selfOf config) (specCfg config) rx db req x := by
  rintro ⟨x, -, hok⟩
  unfold Dhcp.ServerReplyOk at hok
  obtain ⟨-, -, -, ⟨-, -, a, ⟨-, hreach⟩⟩⟩ := hok
  have hnet : Dhcp.netOf req rx = req.ciaddr := by simp [Dhcp.netOf, hty, hci]
  rw [hnet] at hreach
  simp only [specCfg, subnetOf, hpool] at hreach
  obtain ⟨p, hp, hnetp, -⟩ := hreach
  unfold poolAt at hpool
  rw [List.find?_eq_none] at hpool
  have hno := hpool p hp
  rw [← hnetp, hmask p hp] at hno
  simp at hno

/-- RFC 6842 section 3: the reply returns the request's client identifier
unaltered, and a reply that conforms carries only values that decode
(RFC 2132 section 9.14 for option 61). So a client identifier that does not
decode leaves no reply. -/
theorem no_ack_inform_bad_client_id (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (req : Dhcp.Message) (id : Dhcp.Bytes)
    (h61 : req.opts 61 = some id) (hbad : (Dhcp.Kind.decode .clientId id).isNone) :
    ¬ ∃ x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest,
      x.1 = .ackInform req ∧ Dhcp.ServerReplyOk self cfg rx db req x := by
  rintro ⟨⟨s, m, b, d⟩, hx, hok⟩
  dsimp only at hx
  subst hx
  unfold Dhcp.ServerReplyOk at hok
  obtain ⟨⟨want, -, hconf, ⟨hsend, -⟩⟩, -⟩ := hok
  obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨hcopy, -⟩⟩⟩⟩⟩⟩ := hsend
  have hm61 : m.opts 61 = some id := hcopy id h61
  obtain ⟨_, _, _, ⟨_, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, hall, -⟩⟩⟩⟩⟩⟩⟩⟩ :=
    DhcpEncode.conforms_extract b m hconf
  have hdec := hall 61 (by decide) id .clientId hm61 rfl
  rw [Option.isNone_iff_eq_none] at hbad
  rw [hbad] at hdec
  exact absurd hdec (by decide)

/-! ## The steps -/

theorem silent_step_ok (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (req : Dhcp.Message)
    (hop : req.op = .bootRequest) (hty : req.msgType = some .inform)
    (hno : ¬ ∃ x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest,
      x.1 = .ackInform req ∧ Dhcp.ServerReplyOk self cfg rx db req x) :
    Dhcp.ServerStepOk self cfg now rx db req none db := by
  refine ⟨?_, fun x hx => by cases hx⟩
  unfold Dhcp.ServerStep
  simp only [hop, hty, Option.map_none]
  exact ⟨⟨rfl, rfl, rfl⟩, Or.inl ⟨trivial, hno⟩⟩

theorem reply_step_ok (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (req : Dhcp.Message)
    (hop : req.op = .bootRequest) (hty : req.msgType = some .inform)
    (m : Dhcp.Message) (b : Dhcp.Bytes) (d : Dhcp.Dest)
    (hok : Dhcp.ServerReplyOk self cfg rx db req (.ackInform req, m, b, d)) :
    Dhcp.ServerStepOk self cfg now rx db req (some (.ackInform req, m, b, d)) db := by
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Dhcp.ServerStep
    simp only [hop, hty, Option.map_some]
    exact ⟨⟨rfl, rfl, rfl⟩, Or.inr ⟨m, rfl⟩⟩
  · simp only [Option.some.injEq] at hx
    subst hx
    exact hok

/-- DHCPINFORM meets the RFC: from an invariant state, the state is kept,
the outcome is never a refusal, and the step is one `ServerStepOk` allows. -/
theorem inform_contract (inst : server.Memory M B O D J)
    (hi : InformReplyContract) : InformContract inst := by
  intro config s r m iface out o out' hpre hkind h
  have hinv := hpre.inv
  have hreq := hpre.req
  have hroom := hpre.out_len
  have hkf := hpre.key_facts
  have hrf := hpre.reqs_facts
  have hty : m.msgType = some .inform := by rw [hreq.type, hkind]; rfl
  have hop : m.op = .bootRequest := by
    have hd := hreq.direction
    rw [hkind] at hd
    simpa [DhcpDecode.typeOf, Dhcp.MessageType.fromClient] using hd
  have hci : m.ciaddr = ip r.header.ciaddr := hreq.ciaddr
  have hcfg : s.config = config := hinv.cfg
  have hnone : ∀ o1 out1, replyOf m o1 out1 = none → Holds inst config s m iface o1 s out1 :=
    fun o1 out1 hr => DhcpServerShouldR.holds_none inst config s m iface o1 s out1 hr
      (fun _ h => h)
  rcases inform_cases inst s r out o out' h with ⟨hz, rfl⟩ | ⟨hz, hpool, rfl⟩ |
    ⟨hz, hlong, rfl⟩ | ⟨hz, hle, p, ⟨j, k, res, ⟨hp, hpa, hj, ⟨hk, hq, rfl⟩⟩⟩⟩
  · refine ⟨⟨hinv, rfl, (fun h => by cases h), fun _ => ?_⟩, hnone _ _ rfl⟩
    exact silent_step_ok _ _ _ _ _ _ hop hty
      (no_ack_inform_ciaddr_zero _ _ _ _ _ (by rw [hci, hz]; rfl))
  · refine ⟨⟨hinv, rfl, (fun h => by cases h), fun _ => ?_⟩, hnone _ _ rfl⟩
    rw [hcfg, ← hci] at hpool
    have hne : m.ciaddr ≠ 0 := by rw [hci]; exact fun e => hz (ip_eq_zero.mp e)
    exact silent_step_ok _ _ _ _ _ _ hop hty
      (no_ack_inform_no_pool config (sound_masked config hinv.sound) _ _ _ hty hne hpool)
  · -- a client identifier longer than `client_id_bytes_max`: refused (`MsgRefusal`)
    refine ⟨⟨hinv, rfl, fun _ => ⟨rfl, Or.inl ⟨hop, hty, ?_⟩⟩, fun h => absurd rfl h⟩,
      hnone _ _ rfl⟩
    rw [hcfg] at hlong
    have hpres : r.client_id.present = true := by
      cases hpc : r.client_id.present
      · have := hreq.clientIdAbsent hpc; omega
      · rfl
    refine ⟨octs (valueOf (joinedOf inst s) r.client_id), ?_, ?_⟩
    · rw [hreq.clientId]; simp [octetsOf, hpres]
    · have := hreq.clientIdIn
      simp [octs, valueOf]
      omega
  · have hne : m.ciaddr ≠ 0 := by rw [hci]; exact fun e => hz (ip_eq_zero.mp e)
    have hjv : j.val = joinedOf inst s := (joinedOf_of hj).symm
    have hidle : r.client_id.length.val ≤ 255 :=
      le_trans hle (DhcpServerSound.sound_settings _ (hcfg ▸ hinv.sound)).clientIdMax
    obtain ⟨k0, hk0, hkey0, hklen0⟩ := hkf j hjv hidle
    have hkk : k = k0 := by rw [hk] at hk0; exact Result.ok_injective hk0
    subst hkk
    rw [hcfg] at hp hpa hq hle
    have hcond : (m.msgType == some .inform && m.ciaddr != 0) = true := by simp [hty, hne]
    have hnet : Dhcp.netOf m (ip iface) = ip r.header.ciaddr := by
      unfold Dhcp.netOf
      simp only [hcond, ↓reduceIte]
      exact hci
    have prem : ReplyPremises config p k r j m (ip iface) out :=
      { sound := hinv.sound
        pool := hp
        poolOf := by rw [hnet]; exact hpa
        req := hjv ▸ hreq
        idLen := hle
        idLe := hidle
        key := hkey0
        keyLen := hklen0
        requests := hrf j hjv
        room := hroom }
    have hr := hi config p k r j m (ip iface) (dbOf inst s) out res out' prem hty hne hq
    cases res with
    | none =>
      obtain ⟨id, h61, hbad⟩ := hr
      refine ⟨⟨hinv, rfl, (fun h => by cases h), fun _ => ?_⟩, hnone _ _ rfl⟩
      exact silent_step_ok _ _ _ _ _ _ hop hty
        (no_ack_inform_bad_client_id _ _ _ _ _ id h61 hbad)
    | some ld =>
      obtain ⟨len, dest⟩ := ld
      have hfacts := hr.facts
      have h56 := hr.has_56
      have h58 := hr.no_58
      have h59 := hr.no_59
      have hyi := hr.yiaddr_zero
      obtain ⟨hmust, -⟩ := DhcpServerShouldR.must_of_facts hfacts
      obtain ⟨-, -, hok⟩ := hfacts
      have hsend : sendOf m (msgOf (octs (out'.val.take len.val))) = .ackInform m := by
        simp [sendOf, hty]
      refine ⟨⟨hinv, rfl, (fun h => by cases h), fun _ => ?_⟩, ?_, ?_, fun _ _ h => h⟩
      · show Dhcp.ServerStepOk _ _ _ _ _ _
          (some (sendOf m (msgOf (octs (out'.val.take len.val))),
            msgOf (octs (out'.val.take len.val)), octs (out'.val.take len.val), destOf dest)) _
        rw [hsend]
        exact reply_step_ok _ _ _ _ _ _ hop hty _ _ _ hok
      -- `Holds`: the DHCPACK meets `ServerSendShould` (no 'yiaddr', no timers)
      · intro x hx
        simp only [replyOf, hsend, Option.some.injEq] at hx
        subst hx
        refine ⟨fun want _ => DhcpServerShouldR.send_should _ want _ _ hmust h56
          (fun q _ => ⟨h58, h59, hyi⟩) (fun q hq => ?_), fun hq => by cases hq⟩
        rcases hq with hq | hq <;> cases hq
      · intro x hx hx1
        simp only [replyOf, hsend, Option.some.injEq] at hx
        subst hx
        cases hx1

end DhcpServerInform
