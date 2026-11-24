import DhcpEngineServerAckR
import DhcpEngineServerShouldR
import DhcpEngineServerSound

/-! # DHCPREQUEST: `RequestContract`

`request_contract`: `Server::request` (`engines/dhcp/src/server/acknowledge.rs`),
from an invariant state, on a request that is the spec's reading `m` of
the datagram, keeps the invariant and the clock and makes a step
`Dhcp.ServerStepOk` allows (RFC 2131 sections 3.1, 3.2 and 4.3.2): a
request naming another server is silent and changes no lease; an
INIT-REBOOT client the server has no record of, on its correct subnet,
gets no reply; a DHCPNAK changes no lease, and follows a DHCPACK that could not be
built when the client's notion is wrong; a DHCPACK commits the binding
(`AckCommits`). Its replies meet `ServerReplyOk` through `GrantContract`
and `NakContract`, and RFC 2131's SHOULDs on a reply (`Holds`): a DHCPACK to
a SELECTING request answers the offer held for the client with the
request's 'xid', no configuration parameter of the two in conflict, and
the request holds no offer the server did not hold before. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTableR
  DhcpServerConfigR DhcpServerRequestA DhcpServerRequestB DhcpServerCommitR DhcpServerAckR

namespace DhcpServerRequest

variable {M B O D J : Type} (inst : server.Memory M B O D J)

/-- The part of `Server::request` after the server identifier test: the
client's pool, the form of the request, and the answer. -/
def tailOf (s : server.Server M B O D J) (request : server.request.Request) (interface : U32)
    (out : Slice U8) (key : server.Key) :
    Result (server.Outcome × server.Server M B O D J × Slice U8) := do
  let i ← server.receive.net_of request interface
  let o ← server.config.pool_of s.config.pools i
  match o with
  | none => ok (server.Outcome.Silent, s, out)
  | some p =>
    let o1 ← server.receive.request_kind request
    match o1 with
    | none => ok (server.Outcome.Silent, s, out)
    | some k =>
      let b0 ← server.request.Request.identified request
      if b0
      then
        let b ← server.acknowledge.Server.may_acknowledge inst s p key k request.header.xid
        if b
        then
          let (o2, self1, out1) ←
            server.acknowledge.Server.acknowledge inst s request p key k out
          match o2 with
          | none =>
            let b2 ← server.acknowledge.Server.should_nak inst self1 p key k
            if b2
            then
              let (outcome, out2) ← server.acknowledge.Server.nak inst self1 request p out1
              ok (outcome, self1, out2)
            else ok (server.Outcome.Silent, self1, out1)
          | some outcome => ok (outcome, self1, out1)
        else
          let b1 ← server.acknowledge.Server.should_nak inst s p key k
          if b1
          then
            let (outcome, out1) ← server.acknowledge.Server.nak inst s request p out
            ok (outcome, s, out1)
          else ok (server.Outcome.Silent, s, out)
      else ok (server.Outcome.Silent, s, out)

/-- What the answer to a DHCPREQUEST on the client's pool is: silence that
changes nothing (for a request that names no client too), a DHCPNAK that
changes nothing, or a DHCPACK that commits; an INIT-REBOOT client gets an answer only when the server has
its binding or it is off its subnet. -/
def TailOk (s : server.Server M B O D J) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (o : server.Outcome) (s' : server.Server M B O D J) (out' : Slice U8) : Prop :=
  (o = .Silent ∧ s' = s) ∨
  (s' = s ∧ (∃ len dest, o = .Reply len dest ∧
      ReplyFacts s.config rx (dbOf inst s) m (.nak m) len dest out' ∧
      (msgOf (octs (out'.val.take len.val))).has 56 = true) ∧
    (m.isInitRebootRequest = true →
      (dbOf inst s).binding ((specCfg s.config).key m rx) = none →
      (∀ x, m.requestedIp = some x → (specCfg s.config).onSubnet (Dhcp.netOf m rx) x) → False)) ∨
  (AckDone inst s m rx o s' out' ∧
    (m.isInitRebootRequest = true → ∃ b, (dbOf inst s).binding ((specCfg s.config).key m rx) = some b))

theorem init_reboot_of (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (h : m.isInitRebootRequest = true) :
    r.server_id = .Absent ∧ m.ciaddr = 0 ∧ r.header.ciaddr = 0#u32 := by
  unfold Dhcp.Message.isInitRebootRequest at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨_, h54⟩, _⟩, hc⟩ := h
  have hsid := hr.serverId
  unfold Dhcp.Message.has at h54
  refine ⟨?_, hc, ?_⟩
  · cases hs : r.server_id with
    | Absent => rfl
    | Invalid =>
      rw [hs] at hsid
      unfold AddrRel at hsid
      rw [hsid.1] at h54
      cases h54
    | Valid x =>
      rw [hs] at hsid
      unfold AddrRel at hsid
      rw [hsid.1] at h54
      cases h54
  · rw [hr.ciaddr] at hc
    exact (ip_eq_zero _).1 hc

/-- `may_acknowledge` passes a SELECTING request only when `answered` finds
the offer it answers, or the client's live lease holds the address. -/
theorem may_ack_selecting (laws : Laws inst) (s : server.Server M B O D J)
    (hI : Inv inst s.config s) (pool : Usize) (key : server.Key)
    (q a xid : U32) (hp : pool.val < s.config.pools.val.length) (hk : key.length.val ≤ 255)
    (h : server.acknowledge.Server.may_acknowledge inst s pool key (.Selecting q a) xid = ok true) :
    (∃ o, server.acknowledge.Server.answered inst s pool key (.Selecting q a) xid = ok (some o)) ∨
      ∃ j b0, server.receive.Server.binding_of inst s pool key = ok (some j) ∧
        (viewB inst s)[j.val]? = some b0 ∧ live b0 (nowOf s) = true ∧ b0.address = a := by
  unfold server.acknowledge.Server.may_acknowledge at h
  rw [index_of s.config.pools pool _ (List.getElem?_eq_getElem hp), bind_ok] at h
  simp only at h
  obtain ⟨b, -, h⟩ := bind_eq_ok.1 h
  cases b with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨row, hrow, h⟩ := bind_eq_ok.1 h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok.1 h
  obtain ⟨row', hrow', hfound⟩ := binding_of_spec inst laws s hI pool key hp hk
  rw [hrow] at hrow'
  simp only [ok.injEq] at hrow'
  subst hrow'
  obtain ⟨kv, hkv, hkv1, -⟩ := live_binding_spec inst laws s hI row
    (fun j hj => (hfound.hit j hj).2.1) a
  rw [hkv] at hr0
  simp only [ok.injEq] at hr0
  subst hr0
  cases kv with
  | some b1 =>
    obtain ⟨j, hj, hb, hl, ha⟩ := hkv1 b1 rfl
    exact Or.inr ⟨j, b1, by rw [hrow, hj], hb, hl, ha⟩
  | none =>
    simp only at h
    rw [in_range_spec, bind_ok] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_eq_ok.1 h
      cases o with
      | none => simp at h
      | some o => exact Or.inl ⟨o, ho⟩
    · simp at h

theorem tail_spec (hg : GrantContract) (hn : NakContract inst) (laws : Laws inst)
    (s : server.Server M B O D J) (hI : Inv inst s.config s) (r : server.request.Request)
    (m : Dhcp.Message) (iface : U32) (out : Slice U8) (key : server.Key)
    (jsl : Slice U8)
    (hjsl : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.arenas.joined = ok jsl)
    (hr : ReqOf r m jsl.val) (hkind : r.kind = .Request)
    (hid : r.client_id.length.val ≤ s.config.client_id_bytes_max.val)
    (hidle : r.client_id.length.val ≤ 255)
    (hroom : 548 ≤ out.val.length) (hkeyOf : keyOf key = m.key) (hklen : key.length.val ≤ 255)
    (hreqs : ∀ c, server.request.Request.requests r jsl c = ok (m.requests (oct c)))
    (o : server.Outcome) (s' : server.Server M B O D J) (out' : Slice U8)
    (h : tailOf inst s r iface out key = ok (o, s', out')) :
    TailOk inst s m (ip iface) o s' out' := by
  have htype : m.msgType = some .request := by rw [hr.type, hkind]; rfl
  have hsf := sound_of inst s hI
  unfold tailOf at h
  obtain ⟨n, hn', hnv⟩ := net_of_spec r m iface hr hkind
  rw [hn', bind_ok] at h
  obtain ⟨po, hpo, hpat, hplt⟩ := pool_of_spec s.config.pools n
  rw [hpo, bind_ok] at h
  cases po with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
  | some pool =>
    simp only at h
    have hp := hplt pool rfl
    obtain ⟨p, hpp⟩ : ∃ p, s.config.pools.val[pool.val]? = some p :=
      ⟨_, List.getElem?_eq_getElem hp⟩
    have hnet : poolAt s.config.pools.val (Dhcp.netOf m (ip iface)) = some p := by
      rw [← hnv, hpat]
      simp [hpp]
    have hRP : ReplyPremises s.config pool key r jsl m (ip iface) out :=
      ⟨hI.sound, hp, by rw [hnet, hpp], hr, hid, hidle, hkeyOf, hklen, hreqs, hroom⟩
    have hkey : (specCfg s.config).key m (ip iface) = scopedOf s.config.pools.val pool key :=
      key_of_pool s.config pool p hpp m (ip iface) hnet key hkeyOf
    obtain ⟨ko, hko, h⟩ := bind_eq_ok.1 h
    cases ko with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
    | some k =>
      have hks := request_kind_spec r k hko
      simp only at h
      -- an INIT-REBOOT request is of the form `Rebooting`
      have hreboot : m.isInitRebootRequest = true → ∃ a, k = .Rebooting a ∧
          m.requestedIp = some (ip a) := by
        intro hir
        obtain ⟨hsid, _, hc⟩ := init_reboot_of r m hr hir
        cases k with
        | Selecting c a =>
          rw [hks.1] at hsid
          cases hsid
        | Extending a => exact (hks.2.2.1 hc).elim
        | Rebooting a =>
          refine ⟨a, rfl, ?_⟩
          have hq := hr.requested
          rw [hks.2.1] at hq
          unfold AddrRel at hq
          exact hq.2
      -- the binding the server holds for the client
      obtain ⟨row, hrow, hfound⟩ := binding_of_spec inst laws s hI pool key hp hklen
      obtain ⟨hfnone, hfsome⟩ := db_binding_found inst s hI _ row hfound
      have hbound : ∀ j, server.receive.Server.binding_of inst s pool key = ok (some j) →
          ∃ b, (dbOf inst s).binding ((specCfg s.config).key m (ip iface)) = some b := by
        intro j hj
        rw [hrow] at hj
        simp only [ok.injEq] at hj
        subst hj
        obtain ⟨_, b, _, _, hdb⟩ := hfsome j rfl
        exact ⟨_, by rw [hkey]; exact hdb⟩
      -- no DHCPACK to give: a DHCPNAK when the notion of the client is wrong, else silence
      have nakcase : ∀ (outx : Slice U8), 548 ≤ outx.val.length →
          (do
            let b1 ← server.acknowledge.Server.should_nak inst s pool key k
            if b1
            then
              let (outcome, out1) ← server.acknowledge.Server.nak inst s r pool outx
              ok (outcome, s, out1)
            else ok (server.Outcome.Silent, s, outx) : Result _) = ok (o, s', out') →
          TailOk inst s m (ip iface) o s' out' := by
        intro outx hroomx h
        have hRPx : ReplyPremises s.config pool key r jsl m (ip iface) outx :=
          { hRP with room := hroomx }
        obtain ⟨b1, hb1, h⟩ := bind_eq_ok.1 h
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨⟨o3, out1⟩, hnak, h⟩ := bind_eq_ok.1 h
          have h' : (ok (o3, s, out1) : Result _) = ok (o, s', out') := h
          simp only [ok.injEq, Prod.mk.injEq] at h'
          obtain ⟨h1, h2, h3⟩ := h'
          subst h1 h2 h3
          rcases hn s pool key r jsl m (ip iface) (dbOf inst s) outx o3 out1 hjsl hRPx htype hnak with
            hsil | ⟨len, dest, ho3, hfacts, h56⟩
          · exact Or.inl ⟨hsil, rfl⟩
          · refine Or.inr (Or.inl ⟨rfl, ⟨len, dest, ho3, hfacts, h56⟩, ?_⟩)
            intro hir hnone hon
            obtain ⟨a, hka, hreq⟩ := hreboot hir
            subst hka
            rcases should_nak_reboot inst s pool key a hp hb1 with hoff | ⟨j, hj⟩
            · rw [List.getElem?_eq_getElem hp] at hpp
              cases hpp
              exact off_subnet s.config hsf pool _ (List.getElem?_eq_getElem hp) _ hnet a hoff
                (hon _ hreq)
            · obtain ⟨b, hb⟩ := hbound j hj
              rw [hnone] at hb
              cases hb
      obtain ⟨bi, hbi, h⟩ := bind_eq_ok.1 h
      cases bi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
      | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨o2, s1, out1⟩, hack, h⟩ := bind_eq_ok.1 h
        have hk54 : m.has 54 = true → ∃ q a, k = .Selecting q a := by
          intro h54
          have hsv := hr.serverId
          cases k with
          | Selecting q a => exact ⟨q, a, rfl⟩
          | Rebooting a =>
            rw [hks.1] at hsv
            unfold AddrRel at hsv
            simp [Dhcp.Message.has, hsv.1] at h54
          | Extending a =>
            rw [hks.1] at hsv
            unfold AddrRel at hsv
            simp [Dhcp.Message.has, hsv.1] at h54
        have hans : ∀ q a, k = .Selecting q a →
            (∃ o, server.acknowledge.Server.answered inst s pool key k r.header.xid = ok (some o)) ∨
              ∃ j b0, server.receive.Server.binding_of inst s pool key = ok (some j) ∧
                (viewB inst s)[j.val]? = some b0 ∧ live b0 (nowOf s) = true ∧ b0.address = a := by
          intro q a hq
          subst hq
          exact may_ack_selecting inst laws s hI pool key q a r.header.xid hp hklen hb
        rcases acknowledge_spec inst hg hn laws s hI r m (ip iface) pool p hpp hnet key out jsl hjsl
          hRP htype k hko hk54 hans o2 s1 out1 hack with ⟨ho2, hs1, hlen1⟩ | ⟨oc, hoc, hdone⟩ |
            ⟨oc, hoc, hs1, h54, hnak⟩
        · -- the DHCPACK could not be built: the request falls through to the DHCPNAK test
          subst ho2
          rw [hs1] at h
          exact nakcase out1 (by rw [hlen1]; exact hroom) h
        · subst hoc
          have h' : (ok (oc, s1, out1) : Result _) = ok (o, s', out') := h
          simp only [ok.injEq, Prod.mk.injEq] at h'
          obtain ⟨h1, h2, h3⟩ := h'
          subst h1 h2 h3
          refine Or.inr (Or.inr ⟨hdone, ?_⟩)
          intro hir
          obtain ⟨a, hka, _⟩ := hreboot hir
          subst hka
          obtain ⟨j, hj⟩ := may_ack_reboot inst s pool key a hp r.header.xid hb
          exact hbound j hj
        · subst hoc
          rw [hs1] at h
          have h' : (ok (oc, s, out1) : Result _) = ok (o, s', out') := h
          simp only [ok.injEq, Prod.mk.injEq] at h'
          obtain ⟨h1, h2, h3⟩ := h'
          subst h1 h2 h3
          rcases hnak with hsil | ⟨len, dest, ho3, hfacts, h56⟩
          · exact Or.inl ⟨hsil, rfl⟩
          · refine Or.inr (Or.inl ⟨rfl, ⟨len, dest, ho3, hfacts, h56⟩, ?_⟩)
            intro hir
            simp [Dhcp.Message.isInitRebootRequest, h54] at hir
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact nakcase out hroom h

/-! ## The spec's step -/

theorem reply_nak (c : server.config.Config) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
    (m : Dhcp.Message) (htype : m.msgType = some .request) (len : Usize) (dest : server.Dest)
    (out' : Slice U8) (hf : ReplyFacts c rx db m (.nak m) len dest out') :
    replyOf m (.Reply len dest) out' = some (.nak m, msgOf (octs (out'.val.take len.val)),
      octs (out'.val.take len.val), destOf dest) := by
  obtain ⟨_, h2, _⟩ := hf
  simp only [Dhcp.ServerSend.type] at h2
  simp only [replyOf, sendOf, htype, h2]

theorem reply_ack (c : server.config.Config) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
    (m : Dhcp.Message) (htype : m.msgType = some .request) (sl len : Usize) (dest : server.Dest)
    (out' : Slice U8) (hf : ReplyFacts c rx db m (.ackRequest m) len dest out') :
    replyOf m (.Commit sl len dest) out' = some (.ackRequest m,
      msgOf (octs (out'.val.take len.val)), octs (out'.val.take len.val), destOf dest) := by
  obtain ⟨_, h2, _⟩ := hf
  simp only [Dhcp.ServerSend.type] at h2
  simp only [replyOf, sendOf, htype, h2]

theorem step_no54 (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db db' : Dhcp.ServerDb) (m : Dhcp.Message)
    (reply : Option (Dhcp.ServerSend × Dhcp.Message))
    (hop : m.op = .bootRequest) (htype : m.msgType = some .request) (h54 : m.has 54 = false)
    (hinit : m.isInitRebootRequest = true → db.binding (cfg.key m rx) = none →
      (∀ x, m.requestedIp = some x → cfg.onSubnet (Dhcp.netOf m rx) x) → reply = none)
    (hchoice : (reply = none ∧ db.sameLeases db') ∨
      (∃ mm, reply = some (.nak m, mm) ∧ db.sameLeases db') ∨
      (∃ mm, reply = some (.ackRequest m, mm) ∧
        (m.isInitRebootRequest = true → ∃ b, db.binding (cfg.key m rx) = some b) ∧
        Dhcp.AckCommits cfg db db' now rx m mm)) :
    Dhcp.ServerStep self cfg now rx db m reply db' := by
  unfold Dhcp.ServerStep
  simp only [hop, htype, h54, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hinit, hchoice⟩

theorem step_54 (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db db' : Dhcp.ServerDb) (m : Dhcp.Message)
    (reply : Option (Dhcp.ServerSend × Dhcp.Message))
    (hop : m.op = .bootRequest) (htype : m.msgType = some .request) (h54 : m.has 54 = true)
    (sid : Dhcp.IPv4) (hsid : m.serverId = some sid)
    (hsel : self sid → (reply = none ∧ db.sameLeases db') ∨
      (∃ mm, reply = some (.nak m, mm) ∧ db.sameLeases db') ∨
      (∃ mm, reply = some (.ackRequest m, mm) ∧ Dhcp.AckCommits cfg db db' now rx m mm))
    (hnot : ¬ self sid → reply = none ∧ db.sameLeases db') :
    Dhcp.ServerStep self cfg now rx db m reply db' := by
  unfold Dhcp.ServerStep
  simp only [hop, htype, h54, ↓reduceIte, hsid]
  exact ⟨hsel, hnot⟩

theorem step_54_none (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db db' : Dhcp.ServerDb) (m : Dhcp.Message)
    (reply : Option (Dhcp.ServerSend × Dhcp.Message))
    (hop : m.op = .bootRequest) (htype : m.msgType = some .request) (h54 : m.has 54 = true)
    (hsid : m.serverId = none) (h : reply = none ∧ db.sameLeases db') :
    Dhcp.ServerStep self cfg now rx db m reply db' := by
  unfold Dhcp.ServerStep
  simp only [hop, htype, h54, ↓reduceIte, hsid]
  exact h

theorem same_refl (db : Dhcp.ServerDb) : db.sameLeases db := ⟨rfl, rfl, rfl⟩

/-- The answer of the tail, from a request naming no server. -/
theorem answers_no54 (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (m : Dhcp.Message) (iface : U32) (o : server.Outcome) (s' : server.Server M B O D J)
    (out' : Slice U8) (hop : m.op = .bootRequest) (htype : m.msgType = some .request)
    (h54 : m.has 54 = false) (ht : TailOk inst s m (ip iface) o s' out') :
    Answers inst s.config s m iface o s' out' := by
  rcases ht with ⟨ho, hs⟩ | ⟨hs, ⟨len, dest, ho, hf, -⟩, hwhy⟩ | ⟨hdone, hwhy⟩
  · subst ho
    rw [hs]
    refine ⟨hI, rfl, fun h => (by cases h), fun _ => ⟨?_, fun x hx => by cases hx⟩⟩
    exact step_no54 _ _ _ _ _ _ m _ hop htype h54 (fun _ _ _ => rfl)
      (Or.inl ⟨rfl, same_refl _⟩)
  · rw [hs]
    subst ho
    refine ⟨hI, rfl, fun h => (by cases h), fun _ => ⟨?_, ?_⟩⟩
    · rw [reply_nak s.config _ _ m htype len dest out' hf]
      exact step_no54 _ _ _ _ _ _ m _ hop htype h54
        (fun hir hnone hon => (hwhy hir hnone hon).elim)
        (Or.inr (Or.inl ⟨_, rfl, same_refl _⟩))
    · intro x hx
      rw [reply_nak s.config _ _ m htype len dest out' hf] at hx
      cases hx
      obtain ⟨_, _, h3⟩ := hf
      exact h3
  · obtain ⟨⟨sl, len, dest, ho, hf, hac, -⟩, hinv, hnow, -⟩ := hdone
    subst ho
    refine ⟨hinv, hnow, fun h => (by cases h), fun _ => ⟨?_, ?_⟩⟩
    · rw [reply_ack s.config _ _ m htype sl len dest out' hf]
      exact step_no54 _ _ _ _ _ _ m _ hop htype h54
        (fun hir hnone _ => by
          obtain ⟨b, hb⟩ := hwhy hir
          rw [hnone] at hb
          cases hb)
        (Or.inr (Or.inr ⟨_, rfl, hwhy, hac⟩))
    · intro x hx
      rw [reply_ack s.config _ _ m htype sl len dest out' hf] at hx
      cases hx
      obtain ⟨_, _, h3⟩ := hf
      exact h3

/-- The answer of the tail, from a request naming this server. -/
theorem answers_54 (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (m : Dhcp.Message) (iface : U32) (o : server.Outcome) (s' : server.Server M B O D J)
    (out' : Slice U8) (hop : m.op = .bootRequest) (htype : m.msgType = some .request)
    (h54 : m.has 54 = true) (sid : Dhcp.IPv4) (hsid : m.serverId = some sid)
    (hself : selfOf s.config sid) (ht : TailOk inst s m (ip iface) o s' out') :
    Answers inst s.config s m iface o s' out' := by
  rcases ht with ⟨ho, hs⟩ | ⟨hs, ⟨len, dest, ho, hf, -⟩, _⟩ | ⟨hdone, _⟩
  · subst ho
    rw [hs]
    refine ⟨hI, rfl, fun h => (by cases h), fun _ => ⟨?_, fun x hx => by cases hx⟩⟩
    exact step_54 _ _ _ _ _ _ m _ hop htype h54 sid hsid
      (fun _ => Or.inl ⟨rfl, same_refl _⟩) (fun hn => (hn hself).elim)
  · rw [hs]
    subst ho
    refine ⟨hI, rfl, fun h => (by cases h), fun _ => ⟨?_, ?_⟩⟩
    · rw [reply_nak s.config _ _ m htype len dest out' hf]
      exact step_54 _ _ _ _ _ _ m _ hop htype h54 sid hsid
        (fun _ => Or.inr (Or.inl ⟨_, rfl, same_refl _⟩)) (fun hn => (hn hself).elim)
    · intro x hx
      rw [reply_nak s.config _ _ m htype len dest out' hf] at hx
      cases hx
      obtain ⟨_, _, h3⟩ := hf
      exact h3
  · obtain ⟨⟨sl, len, dest, ho, hf, hac, -⟩, hinv, hnow, -⟩ := hdone
    subst ho
    refine ⟨hinv, hnow, fun h => (by cases h), fun _ => ⟨?_, ?_⟩⟩
    · rw [reply_ack s.config _ _ m htype sl len dest out' hf]
      exact step_54 _ _ _ _ _ _ m _ hop htype h54 sid hsid
        (fun _ => Or.inr (Or.inr ⟨_, rfl, hac⟩)) (fun hn => (hn hself).elim)
    · intro x hx
      rw [reply_ack s.config _ _ m htype sl len dest out' hf] at hx
      cases hx
      obtain ⟨_, _, h3⟩ := hf
      exact h3

/-- RFC 2131's SHOULDs on the tail's reply (`Holds`). -/
theorem holds_of_tail (s : server.Server M B O D J) (m : Dhcp.Message) (iface : U32)
    (o : server.Outcome) (s' : server.Server M B O D J) (out' : Slice U8)
    (htype : m.msgType = some .request) (ht : TailOk inst s m (ip iface) o s' out') :
    Holds inst s.config s m iface o s' out' := by
  rcases ht with ⟨ho, hs⟩ | ⟨hs, ⟨len, dest, ho, hf, h56⟩, -⟩ | ⟨hdone, -⟩
  · subst ho
    rw [hs]
    exact DhcpServerShouldR.holds_none inst _ s m iface _ s out' rfl (fun _ h => h)
  · subst ho
    rw [hs]
    obtain ⟨hmust, -⟩ := DhcpServerShouldR.must_of_facts hf
    have hr := reply_nak s.config _ _ m htype len dest out' hf
    refine ⟨fun x hx => ?_, fun x hx hx1 => ?_, fun _ _ h => h⟩
    · rw [hr] at hx
      cases hx
      refine ⟨fun want _ => DhcpServerShouldR.send_should _ want _ _ hmust h56
        (fun q hq => by cases hq) (fun q hq => by rcases hq with hq | hq <;> cases hq),
        fun hq => by cases hq⟩
    · rw [hr] at hx
      cases hx
      cases hx1
  · obtain ⟨⟨sl, len, dest, ho, hf, -, h56, htimes, hheld⟩, -, -, hsub⟩ := hdone
    subst ho
    obtain ⟨hmust, -⟩ := DhcpServerShouldR.must_of_facts hf
    have hr := reply_ack s.config _ _ m htype sl len dest out' hf
    refine ⟨fun x hx => ?_, fun x hx hx1 => ?_, fun _ => hsub⟩
    · rw [hr] at hx
      cases hx
      exact ⟨fun want hw => DhcpServerShouldR.send_should _ want _ _ hmust h56
        (fun q hq => by cases hq) (fun q _ => htimes want hw), fun _ h54 => hheld h54⟩
    · rw [hr] at hx
      cases hx
      cases hx1

/-! ## The contract -/

/-- DHCPREQUEST (RFC 2131 sections 3.1, 3.2 and 4.3.2), from the reply
contracts. -/
theorem request_contract (hg : GrantContract) (hn : NakContract inst) : RequestContract inst := by
  intro config s r m iface out o s' out' hpre hkind h
  obtain ⟨laws, hI, hr0, hroom, hkf, hrf⟩ := hpre
  obtain rfl : s.config = config := hI.cfg
  have htype : m.msgType = some .request := by rw [hr0.type, hkind]; rfl
  have hop : m.op = .bootRequest := by
    have hd := hr0.direction
    rw [hkind] at hd
    simpa [DhcpDecode.typeOf, Dhcp.MessageType.fromClient] using hd
  have hsid := hr0.serverId
  unfold server.acknowledge.Server.request at h
  -- a client identifier longer than the server keeps: silent, nothing changed (RFC 2131
  -- section 4.2: servers "are not required to respond to every DHCPDISCOVER and DHCPREQUEST")
  by_cases hlong : r.client_id.length > s.config.client_id_bytes_max
  · simp only [hlong, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨hI, rfl, fun h => (by cases h), fun _ => ⟨?_, fun x hx => by cases hx⟩⟩,
      DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
    cases h54 : m.has 54 with
    | false =>
      exact step_no54 _ _ _ _ _ _ m _ hop htype h54 (fun _ _ _ => rfl)
        (Or.inl ⟨rfl, same_refl _⟩)
    | true =>
      cases hsv : m.serverId with
      | none => exact step_54_none _ _ _ _ _ _ m _ hop htype h54 hsv ⟨rfl, same_refl _⟩
      | some sid =>
        exact step_54 _ _ _ _ _ _ m _ hop htype h54 sid hsv
          (fun _ => Or.inl ⟨rfl, same_refl _⟩) (fun _ => ⟨rfl, same_refl _⟩)
  simp only [hlong, ↓reduceIte] at h
  have hid : r.client_id.length.val ≤ s.config.client_id_bytes_max.val := by
    have : ¬ s.config.client_id_bytes_max.val < r.client_id.length.val := hlong
    omega
  have hidle : r.client_id.length.val ≤ 255 :=
    le_trans hid (DhcpServerSound.sound_settings _ hI.sound).clientIdMax
  obtain ⟨jsl, jback, hjsl, -, -⟩ := laws.joined s.arenas.joined
  have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
  obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
  have hreqs := hrf jsl hjv
  have hr : ReqOf r m jsl.val := hjv ▸ hr0
  rw [hjsl, bind_ok, hkey, bind_ok] at h
  cases hs : r.server_id with
  | Absent =>
    rw [hs] at h hsid
    simp only at h
    unfold AddrRel at hsid
    have h54 : m.has 54 = false := by simp [Dhcp.Message.has, hsid.1]
    have ht : tailOf inst s r iface out key = ok (o, s', out') := h
    have htail := tail_spec inst hg hn laws s hI r m iface out key jsl hjsl hr hkind hid hidle
      hroom hkeyOf hklen hreqs o s' out' ht
    exact ⟨answers_no54 inst s hI m iface o s' out' hop htype h54 htail,
      holds_of_tail inst s m iface o s' out' htype htail⟩
  | Invalid =>
    rw [hs] at h hsid
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, _⟩ := h
    subst h1 h2
    unfold AddrRel at hsid
    have h54 : m.has 54 = true := by simp [Dhcp.Message.has, hsid.1]
    refine ⟨⟨hI, rfl, fun h => (by cases h), fun _ => ⟨?_, fun x hx => by cases hx⟩⟩,
      DhcpServerShouldR.holds_none inst _ _ m iface _ _ _ rfl (fun _ h => h)⟩
    exact step_54_none _ _ _ _ _ _ m _ hop htype h54 hsid.2 ⟨rfl, same_refl _⟩
  | Valid chosen =>
    rw [hs] at h hsid
    simp only at h
    unfold AddrRel at hsid
    have h54 : m.has 54 = true := by simp [Dhcp.Message.has, hsid.1]
    obtain ⟨ob, hob, hobiff⟩ := own_address_spec s.config.pools chosen
    rw [hob, bind_ok] at h
    cases ob with
    | true =>
      simp only [↓reduceIte] at h
      have ht : tailOf inst s r iface out key = ok (o, s', out') := h
      have htail := tail_spec inst hg hn laws s hI r m iface out key jsl hjsl hr hkind hid hidle
        hroom hkeyOf hklen hreqs o s' out' ht
      exact ⟨answers_54 inst s hI m iface o s' out' hop htype h54 _ hsid.2 (hobiff.1 rfl) htail,
        holds_of_tail inst s m iface o s' out' htype htail⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s1, hforget, h⟩ := bind_eq_ok.1 h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, _⟩ := h
      subst h1 h2
      obtain ⟨hinv, hnow, hsame⟩ := forget_inv inst laws s s1 hI key hforget
      obtain ⟨-, -, -, -, -, -, -, -, -, hoffers⟩ :=
        forget_offer_spec inst laws s hI.olen key s1 hforget
      refine ⟨⟨hinv, hnow, fun h => (by cases h), fun _ => ⟨?_, fun x hx => by cases hx⟩⟩,
        DhcpServerShouldR.holds_none inst _ s m iface _ _ _ rfl (fun x hx => by
          rw [hoffers] at hx
          exact List.mem_of_mem_filter hx)⟩
      exact step_54 _ _ _ _ _ _ m _ hop htype h54 _ hsid.2
        (fun hself => absurd (hobiff.2 hself) (by simp)) (fun _ => ⟨rfl, hsame⟩)

end DhcpServerRequest
