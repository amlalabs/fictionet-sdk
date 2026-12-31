import DhcpEngine.Lemmas.Server.Total.Offer
import DhcpEngine.Effect.Server.Receive.InRange
import DhcpEngine.Effect.Server.Receive.PolicyDuration
import DhcpEngine.Effect.Server.Receive.ZeroSeconds
import DhcpEngine.Effect.Server.Receive.Remaining
import DhcpEngine.Effect.Server.Receive.RequestKind
import DhcpEngine.Lemmas.Server.Total.Available
import DhcpEngine.Lemmas.Server.Answered
import DhcpEngine.Lemmas.Server.AckR
import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Lemmas.Server.Grant.Reply
import DhcpEngine.Effect.Server.Request.RequestAddress
import DhcpEngine.Lemmas.Server.Quota
import DhcpEngine.Effect.Values.DurLe
import DhcpEngine.Effect.Server.Acknowledge.Acked
import DhcpEngine.Effect.Server.Acknowledge.OwnedElsewhere
import DhcpEngine.Effect.Server.Acknowledge.Extendable
import DhcpEngine.Effect.Server.Acknowledge.NotionWrong
import DhcpEngine.Effect.Server.Acknowledge.Acknowledge
import DhcpEngine.Effect.Server.Acknowledge.Request

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerDiscover DhcpServerTotalGrant DhcpServerTotalDiscover
open DhcpAddress (num)

namespace DhcpServerTotalRequest

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

theorem authority_total (c : server.config.Config) (a : U32) :
    ∃ b, server.receive.authority c a = ok b := by
  obtain ⟨b, hb, -⟩ := DhcpServerConfigR.authority_spec c a
  exact ⟨b, hb⟩

theorem policy_duration_total (c : server.config.Config) (w : Option Duration) :
    ∃ d, server.receive.policy_duration c w = ok d := by
  have eff := DhcpServerRecv.policy_duration_effect c w
  cases w with
  | none => exact ⟨_, (eff _).2 .no_ask⟩
  | some w =>
    cases hr : c.rules.honors_requested_lease with
    | false => exact ⟨_, (eff _).2 (.ignored hr)⟩
    | true =>
      obtain ⟨z, hz⟩ : ∃ z, server.receive.zero_seconds w = ok z := by
        cases w with
        | Seconds n => exact ⟨_, DhcpServerRecv.zero_seconds_seconds n⟩
        | Infinity => exact ⟨_, DhcpServerRecv.zero_seconds_infinity⟩
      obtain ⟨b, hb⟩ : ∃ b, dur_le w c.rules.maximum_lease = ok b := ⟨_, DhcpEffect.dur_le_eq _ _⟩
      cases z with
      | true => exact ⟨_, (eff _).2 (.zero hr hz)⟩
      | false =>
        cases b with
        | true => exact ⟨_, (eff _).2 (.within hr hz hb)⟩
        | false => exact ⟨_, (eff _).2 (.capped hr hz hb)⟩

theorem extendable_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (a : U32) :
    ∃ b, server.acknowledge.State.extendable inst s config p key a = ok b := by
  have hpool := DhcpEncode.slice_idx _ _ hp
  obtain ⟨b, hb⟩ := authority_total config a
  obtain ⟨rng, hrng⟩ : ∃ x, server.receive.in_range (config.pools.val[p.val]'hp) a = ok x :=
    ⟨_, DhcpServerRecv.in_range_eq _ _⟩
  cases hc : (b && rng) with
  | true =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, (DhcpServerAck.extendable_effect inst s config p key a _).2
        (.authorized hpool hb hrng)⟩
  | false =>
    obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hk
    cases row with
    | none =>
      exact ⟨_, (DhcpServerAck.extendable_effect inst s config p key a _).2
        (.no_row hpool hb hrng hc hrow)⟩
    | some j =>
      obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
      obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
      exact ⟨_, (DhcpServerAck.extendable_effect inst s config p key a _).2
        (.row hpool hb hrng hc hrow hbj htt (active_spec _ _))⟩

theorem may_acknowledge_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (kind : server.receive.RequestKind) :
    ∃ b, server.acknowledge.State.may_acknowledge inst s config p key kind = ok b := by
  have hav := available_total inst laws config s inv p key hk
  have hpool := DhcpEncode.slice_idx _ _ hp
  have eff := DhcpServerAck.may_acknowledge_effect inst s config p key kind
  cases kind with
  | Selecting c a =>
    obtain ⟨v, hv⟩ := hav a
    exact ⟨_, (eff _).2 (.sel hpool hv)⟩
  | Rebooting a =>
    obtain ⟨on, hon⟩ : ∃ x, server.config.on_pool (config.pools.val[p.val]'hp) a = ok x :=
      ⟨_, on_pool_spec _ _⟩
    cases on with
    | false => exact ⟨_, (eff _).2 (.reboot_off hpool hon)⟩
    | true =>
    obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hk
    cases row with
    | none => exact ⟨_, (eff _).2 (.reboot_no_row hpool hon hrow)⟩
    | some j =>
      obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
      obtain ⟨v, hv⟩ := hav a
      exact ⟨_, (eff _).2 (.reboot_row hpool hon hrow hbj hv)⟩
  | Extending a =>
    obtain ⟨on, hon⟩ : ∃ x, server.config.on_pool (config.pools.val[p.val]'hp) a = ok x :=
      ⟨_, on_pool_spec _ _⟩
    cases on with
    | false => exact ⟨_, (eff _).2 (.extend_off hpool hon)⟩
    | true =>
    obtain ⟨e, he⟩ := extendable_total inst laws config s inv p hp key hk a
    cases e with
    | false => exact ⟨_, (eff _).2 (.extend_refused hpool hon he)⟩
    | true =>
      obtain ⟨v, hv⟩ := hav a
      exact ⟨_, (eff _).2 (.extend hpool hon he hv)⟩

theorem owned_elsewhere_total (c : server.config.Config) (b : server.Binding) (n : U64) :
    ∃ x, server.acknowledge.owned_elsewhere c b n = ok x := by
  obtain ⟨a, ha⟩ := authority_total c (num b.address)
  exact ⟨_, DhcpServerAck.owned_elsewhere_eq c b n (active_spec b n) ha⟩

theorem notion_wrong_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (j : Usize) (hj : j.val < s.bindings_len.val) (a : U32) :
    ∃ b, server.acknowledge.State.notion_wrong inst s config p key j a = ok b := by
  have eff := DhcpServerAck.notion_wrong_effect inst s config p key j a
  obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j hj
  obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
  obtain ⟨o, ho⟩ := owned_elsewhere_total config bj t
  cases o with
  | true => exact ⟨_, (eff _).2 (.owned hbj htt ho)⟩
  | false =>
    by_cases hd : num bj.address = a
    · obtain ⟨v, hv⟩ := available_total inst laws config s inv p key hk a
      exact ⟨_, (eff _).2 (.same hbj htt ho hd (DhcpEncode.slice_idx _ _ hp) (active_spec _ _)
        (DhcpServerRecv.in_range_eq _ _) hv)⟩
    · exact ⟨_, (eff _).2 (.moved hbj htt ho hd)⟩

theorem should_nak_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (kind : server.receive.RequestKind) :
    ∃ b, server.acknowledge.State.should_nak inst s config p key kind = ok b := by
  have hpool := DhcpEncode.slice_idx _ _ hp
  have eff := DhcpServerAck.should_nak_effect inst s config p key kind
  obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hk
  cases kind with
  | Selecting c a => exact ⟨_, (eff _).2 (.selecting hpool)⟩
  | Rebooting a =>
    obtain ⟨on, hon⟩ : ∃ x, server.config.on_pool (config.pools.val[p.val]'hp) a = ok x :=
      ⟨_, on_pool_spec _ _⟩
    cases on with
    | false => exact ⟨_, (eff _).2 (.reboot_off hpool hon)⟩
    | true =>
    cases row with
    | none => exact ⟨_, (eff _).2 (.reboot_no_row hpool hon hrow)⟩
    | some j =>
      obtain ⟨x, hx⟩ := notion_wrong_total inst laws config s inv p hp key hk j (hrowl j rfl) a
      exact ⟨_, (eff _).2 (.reboot_row hpool hon hrow hx)⟩
  | Extending a =>
    cases hauth : (config.pools.val[p.val]'hp).authority with
    | Defers => exact ⟨_, (eff _).2 (.extend_defers hpool hauth)⟩
    | Extends =>
    obtain ⟨on, hon⟩ : ∃ x, server.config.on_pool (config.pools.val[p.val]'hp) a = ok x :=
      ⟨_, on_pool_spec _ _⟩
    cases on with
    | false => exact ⟨_, (eff _).2 (.extend_off hpool hauth hon)⟩
    | true =>
    cases row with
    | none => exact ⟨_, (eff _).2 (.extend_no_row hpool hauth hon hrow)⟩
    | some j =>
      obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
      exact ⟨_, (eff _).2 (.extend_row hpool hauth hon hrow hbj)⟩

theorem remaining_total (t : U64) (e : Option U64) :
    ∃ d, server.receive.remaining t e = ok d := by
  have eff := DhcpServerRecv.remaining_effect t e
  cases e with
  | none => exact ⟨_, (eff _).2 .infinite⟩
  | some x =>
    by_cases hgt : x > t
    · obtain ⟨z, hz, -⟩ := Library.ok_of_spec (U64.sub_spec (x := x) (y := t)
        (by have := (UScalar.lt_equiv _ _).1 hgt; omega))
      exact ⟨_, (eff _).2 (.left hgt hz)⟩
    · exact ⟨_, (eff _).2 (.gone hgt)⟩

theorem new_lease_total (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (inv : Inv inst config s)
    (r : server.request.Request) (offer : Option server.Offer) (auth : Bool) :
    ∃ x, server.acknowledge.State.new_lease inst s config r offer auth = ok x := by
  have eff := DhcpServerAck.new_lease_effect inst s config r offer auth
  obtain ⟨t, htt, htv⟩ := DhcpServerRequestA.now_s_spec inst s
  have htb : t.val ≤ 2 ^ 62 := by rw [htv]; exact DhcpServerRequestB.now_bound inst s config inv
  cases offer with
  | some o =>
    obtain ⟨e, he, -⟩ := DhcpServerRequestA.deadline_s_spec t (DhcpServerView.leaseOf o.lease_s) htb
    exact ⟨_, (eff _).2 (.offered htt he)⟩
  | none =>
    cases auth with
    | false => exact ⟨_, (eff _).2 .refused⟩
    | true =>
      obtain ⟨d, hd⟩ := policy_duration_total config r.lease
      obtain ⟨e, he, -⟩ := DhcpServerRequestA.deadline_s_spec t d htb
      exact ⟨_, (eff _).2 (.policy hd htt he)⟩

theorem ack_lease_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s)
        (r : server.request.Request)
    (row : Option Usize) (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (offer : Option server.Offer) (a : U32) :
    ∃ x, server.acknowledge.State.ack_lease inst s config r row offer a = ok x := by
  have eff := DhcpServerAck.ack_lease_effect inst s config r row offer a
  obtain ⟨b, hb⟩ := authority_total config a
  obtain ⟨kb, hkb⟩ := DhcpServerRequestB.keeps_expiry_total r
  obtain ⟨kv, hkv, -⟩ := DhcpServerRequestB.live_binding_spec inst laws s config inv row hrowl a
  obtain ⟨x, hx⟩ := new_lease_total inst s config inv r offer b
  cases hc : (!b || kb) with
  | false => exact ⟨_, (eff _).2 (.fresh hb hkb hc hx)⟩
  | true =>
    cases kv with
    | none => exact ⟨_, (eff _).2 (.unkept hb hkb hc hkv hx)⟩
    | some b1 =>
      obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
      obtain ⟨d, hd⟩ := remaining_total t b1.expires_s
      exact ⟨_, (eff _).2 (.kept hb hkb hc hkv htt hd)⟩

theorem commit_total (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (inv : Inv inst config s) (sl : Usize) (hle : sl.val ≤ s.bindings_len.val)
    (hsl : sl.val < (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.bindings).length)
    (nb : server.Binding) :
    ∃ s', server.acknowledge.State.commit inst s config sl nb = ok s' := by
  obtain ⟨sb, back, href, ⟨hmut, hback⟩⟩ := laws.bindings s.bindings
  have hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings =
      sb.val := by simp [viewOf, href]
  have hblen : s.bindings_len.val ≤ sb.val.length := by rw [← hview]; exact inv.blen
  rw [hview] at hsl
  obtain ⟨p', newLen, -, hcom, -, -⟩ := DhcpServerPlacesCommit.commit_places_inv inst laws s config
      sl nb
    sb back href hmut hback hblen hle hsl inv.placesGeom inv.placesCounts
  exact ⟨_, hcom⟩

theorem acknowledge_total (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (inv : Inv inst config s) {p key r j m out} (h : Prem config p key r j m out)
    (hj : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
    (rx : Dhcp.IPv4)
    (hpo : poolAt config.pools.val (Dhcp.netOf m rx) = config.pools.val[p.val]?)
    (hid : r.client_id.length.val ≤ config.rules.client_id_bytes.val)
    (kind : server.receive.RequestKind)
    (hkind : server.receive.request_kind r = ok (some kind)) (hkr : r.kind = .Request) :
    ∃ x, server.acknowledge.State.acknowledge inst s config r p key kind out = ok x ∧
      (x.1 = none → x.2.1 = s ∧ x.2.2.val.length = out.val.length) := by
  have eff := DhcpServerAck.acknowledge_effect inst s config r p key kind out
  obtain ⟨ra, hra⟩ : ∃ o, server.request.Request.request_address r = ok o := by
    exact ⟨_, DhcpServerReq.request_address_eq r⟩
  cases ra with
  | none => exact ⟨_, (eff _).2 (.no_address hra), fun _ => ⟨rfl, rfl⟩⟩
  | some a =>
  obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key h.keyLen
  obtain ⟨v, hv, -⟩ := grantable_spec inst config s laws inv p key h.keyLen h.pool row hrowl
      a
  cases v with
  | false => exact ⟨_, (eff _).2 (.refused hra hrow hv), fun _ => ⟨rfl, rfl⟩⟩
  | true =>
  obtain ⟨hw, hhw, -⟩ := DhcpServerReq.hardware_spec r
  obtain ⟨sb, _, hsb, -, -⟩ := laws.bindings s.bindings
  have hvb : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings = sb.val := by
    simp [viewOf, hsb]
  obtain ⟨q, hq⟩ := DhcpServerAck.lease_within_quota_total inst s config p key row hw sb hsb
    (by rw [← hvb]; exact inv.blen) hrowl
    (fun b hb =>
      let hr := inv.rows b (by simpa [rowsOf, hvb] using hb)
      ⟨hr.hardware, hr.key⟩) h.keyLen
  cases q with
  | false => exact ⟨_, (eff _).2 (.over_quota hra hrow hv hhw hq), fun _ => ⟨rfl, rfl⟩⟩
  | true =>
  obtain ⟨offer, hoffer, hofferv⟩ := DhcpServerAnswered.answered_spec inst config laws s inv
    p key h.keyLen kind
  have hks := DhcpServerRequestB.request_kind_spec r kind hkind
  have hoffok : ∀ o, offer = some o → OfferOk config o ∧ r.header.ciaddr = 0#u32 := by
    intro o ho
    obtain ⟨hmem, -, -, ⟨q, a', ⟨hq', -⟩⟩⟩ := hofferv o ho
    subst hq'
    exact ⟨inv.offers o hmem, hks.2.2⟩
  obtain ⟨al, hal⟩ := ack_lease_total inst laws config s inv r row hrowl offer a
  cases al with
  | none => exact ⟨_, (eff _).2 (.no_lease hra hrow hv hhw hq hoffer hal), fun _ => ⟨rfl, rfl⟩⟩
  | some l =>
  obtain ⟨lease, exp⟩ := l
  have hlf := DhcpServerRequestB.ack_lease_spec inst laws s config inv r m h.req row
    (fun j hj => by have := hrowl j hj; simpa using this) offer (fun o ho => (hoffok o ho).1) a
    lease exp hal
  obtain ⟨sl, hsl⟩ := DhcpServerTotalDiscover.slot_total inst laws config s inv row
  cases sl with
  | none => exact ⟨_, (eff _).2 (.no_slot hra hrow hv hhw hq hoffer hal hsl), fun _ => ⟨rfl, rfl⟩⟩
  | some sl =>
  obtain ⟨hsj, hsn⟩ := DhcpServerRequestB.slot_spec inst laws s config inv row sl hsl
  obtain ⟨rprm⟩ := params_of_spec inst config s laws inv row hrowl
  have grant : DhcpServerAck.AckGrant inst s config r p key kind a row hw offer lease exp sl
      rprm.params j :=
    ⟨hra, hrow, hv, hhw, hq, hoffer, hal, hsl, rprm.result, hj⟩
  -- the selection context the code builds
  obtain ⟨ctx, hctx, hcx⟩ : ∃ ctx : server.select.Context,
      ctx = (DhcpServerAck.ackContext config p key r j rprm.params) ∧
        DhcpServerChoice.CtxIs ctx config p key r j rprm.params :=
    ⟨_, rfl, DhcpServerChoice.CtxIs.self _⟩
  obtain ⟨⟨o3, out1⟩, hgr⟩ := grant_total (h.of_ctx hcx)
    (by rw [hcx.binding]; exact rprm.count_le) (by rw [hcx.binding]; exact rprm.entries_ok)
    .Ack a lease (DhcpServerReplyCfg.LeaseOk.ne_zero hlf.fine)
  have hk : server.acknowledge.acked
      (DhcpServerAck.ackContext config p key r j rprm.params) a lease out = ok (o3, out1) := by
    rw [DhcpServerAck.acked_eq, ← hctx]
    exact hgr
  cases o3 with
  | none =>
    exact ⟨_, (eff _).2 (.granted grant hk .unencoded), fun _ => ⟨rfl,
      DhcpServerOutLen.grant_len (h.of_ctx hcx) (by rw [hcx.binding]; exact rprm.count_le)
      (by rw [hcx.binding]; exact rprm.entries_ok)
      .Ack a lease (DhcpServerReplyCfg.LeaseOk.ne_zero hlf.fine) _ hgr⟩⟩
  | some res =>
  obtain ⟨len, dest, recorded⟩ := res
  have hblen := inv.blen
  have hle : sl.val ≤ s.bindings_len.val := by
    cases row with
    | some j => rw [hsj j rfl]; exact le_of_lt (hrowl j rfl)
    | none =>
      rcases hsn rfl with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact le_of_eq h1
      · exact le_of_lt h1
  have hslv : sl.val < (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.bindings).length := by
    cases row with
    | some j =>
      rw [hsj j rfl]; have := hrowl j rfl; omega
    | none =>
      rcases hsn rfl with ⟨h1, h2⟩ | ⟨h1, -⟩
      · rw [h1]; exact h2
      · omega
  -- the binding the code commits
  obtain ⟨s1, hs1⟩ := commit_total inst laws s config inv sl hle hslv
    { pool := p, key := key, hardware := hw, address := DhcpAddress.addr a, expires_s := exp,
      state := .Live,
      params := recorded }
  -- the parameters `grant` returns, through its contract
  let db : Dhcp.ServerDb :=
    ⟨fun _ => some { addr := 0, expiry := none, t1 := none, t2 := none,
                     params := paramsOf rprm.params, released := false },
     fun _ => False, fun _ => none, fun _ => none⟩
  have hidle : r.client_id.length.val ≤ 255 :=
    le_trans hid inv.sound.rules.clientIdBytes
  have hRP : ReplyPremises config p key r j m rx out :=
    { sound := h.sound, pool := h.pool, poolOf := hpo, req := h.req, idLen := hid,
      idLe := hidle, key := h.key, keyLen := h.keyLen, requests := h.requests, room := h.room }
  have hgf := DhcpServerGrantReply.grant_spec_of hcx
    m rx db .Ack a lease out len dest recorded out1 hgr hRP
    (fun _ => rfl) rprm.count_le rprm.entries_ok rprm.codes_ok
    (DhcpServerReplyCfg.LeaseOk.ne_zero hlf.fine)
    (DhcpServerReplyCfg.LeaseOk.ne_max hlf.fine)
    (Or.inr ⟨rfl, by rw [h.req.type, hkr]; rfl,
      DhcpServerAckR.request_address_spec r m h.req _ hra a rfl⟩)
  have hrc := hgf.count_le
  have hre := hgf.entries_ok
  have hglen := hgf.out_len
  cases offer with
  | none =>
    obtain ⟨retry, hr, -⟩ := DhcpServerRetry.retry_spec inst laws s config inv kind row hrowl
      rprm.params hRP recorded hrc hre
    cases retry with
    | false => exact ⟨_, (eff _).2 (.granted grant hk (.refused hr)), fun _ => ⟨rfl, hglen⟩⟩
    | true =>
    have hc1 := DhcpServerRequestB.commit_spec inst laws s config inv sl hle hslv _ s1 hs1
    have hoff : offersOf inst s1 = offersOf inst s := by
      unfold offersOf; rw [hc1.offers, hc1.offers_len]
    obtain ⟨s2, hs2⟩ := forget_offer_total inst laws s1 config
      (by rw [hc1.offers, hc1.offers_len]; exact inv.olen)
      (by rw [hoff]; intro o ho; exact (inv.offers o ho).key)
      hc1.places_geom hc1.places_counts key h.keyLen
    exact ⟨_, (eff _).2 (.granted grant hk (.fresh hr hs1 hs2)), fun h => nomatch h⟩
  | some ofr =>
    obtain ⟨hmem, -⟩ := hofferv ofr rfl
    have hok := inv.offers ofr hmem
    obtain ⟨cf, hcf, -⟩ := DhcpServerAnswered.conflicts_spec ofr.params recorded
      (DhcpEffect.durLe (DhcpServerView.leaseOf ofr.lease_s) lease &&
        DhcpEffect.durLe lease (DhcpServerView.leaseOf ofr.lease_s))
      hok.count hok.entries hrc hre
    cases cf with
    | true =>
      obtain ⟨⟨o5, out2⟩, hn⟩ := nak_total inst s config
        { h with room := by rw [hglen]; exact h.room } hj
      exact ⟨_, (eff _).2 (.granted grant hk (.conflict hcf hn)), fun h => nomatch h⟩
    | false => exact ⟨_, (eff _).2 (.granted grant hk (.answers hcf hs1)), fun h => nomatch h⟩

/-- DHCPREQUEST returns from every invariant state. -/
theorem request_total (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (r : server.request.Request) (m : Dhcp.Message) (iface : U32) (out : Slice U8)
    (hpre : Premises inst config s r m out) (hkr : r.kind = .Request) :
    ∃ x, server.acknowledge.State.request inst s config r iface out = ok x := by
  have laws := hpre.laws
  have inv := hpre.inv
  have hreq := hpre.req
  have hroom := hpre.out_len
  have hkf := hpre.key_facts
  have hrf := hpre.reqs_facts
  have eff := DhcpServerAck.request_effect inst s config r iface out
  by_cases hlong : r.client_id.length > config.rules.client_id_bytes
  · exact ⟨_, (eff _).2 (.long hlong)⟩
  have hid : r.client_id.length.val ≤ config.rules.client_id_bytes.val := by
    have : ¬ config.rules.client_id_bytes.val < r.client_id.length.val := hlong
    omega
  have hidle : r.client_id.length.val ≤ 255 :=
    le_trans hid inv.sound.rules.clientIdBytes
  obtain ⟨jsl, jback, hjsl, ⟨-, -⟩⟩ := laws.joined s.joined
  have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
  obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
  have hreqs := hrf jsl hjv
  obtain ⟨net, hnet, hnetv⟩ := DhcpServerConfigR.net_of_spec r m iface (hjv ▸ hreq) hkr
  -- the part after the server identifier test
  have tail : ∃ x, DhcpServerAck.TailRun inst s config r iface key out x := by
    obtain ⟨po, hpo, hpov, hpol⟩ := DhcpServerPoolsD.pool_of_spec config.pools net
    cases po with
    | none => exact ⟨_, .no_pool hnet hpo⟩
    | some p =>
    have hp := hpol p rfl
    have hpoolOf : poolAt config.pools.val (Dhcp.netOf m (ip iface)) =
        config.pools.val[p.val]? := by
      rw [← hnetv, ← hpov]
      rfl
    have hprem : Prem config p key r jsl m out :=
      { sound := inv.sound, pool := hp, req := hjv ▸ hreq, key := hkeyOf,
        keyLen := hklen, requests := hreqs, room := hroom }
    obtain ⟨rk, hrk⟩ : ∃ o, server.receive.request_kind r = ok o := by
      have eff := DhcpServerRecv.request_kind_effect r
      cases hs : r.server_id <;> cases hq : r.requested <;>
        by_cases hc : r.header.ciaddr = 0#u32
      all_goals first
        | exact ⟨_, (eff _).2 (.selecting hs hq hc)⟩
        | exact ⟨_, (eff _).2 (.rebooting hs hq hc)⟩
        | exact ⟨_, (eff _).2 (.extending hs hq hc)⟩
        | exact ⟨_, (eff _).2 (.unformed (fun _ _ h1 h2 => by simp_all)
            (fun _ h1 h2 => by simp_all) (fun h1 h2 => by simp_all))⟩
    cases rk with
    | none => exact ⟨_, .no_kind hnet hpo hrk⟩
    | some k =>
    obtain ⟨bi, hbi⟩ : ∃ b, server.request.Request.identified r = ok b := ⟨_, rfl⟩
    cases bi with
    | false => exact ⟨_, .unidentified hnet hpo hrk hbi⟩
    | true =>
    have ask : DhcpServerAck.TailAsk config r iface p k := ⟨⟨net, hnet, hpo⟩, hrk, hbi⟩
    obtain ⟨b, hb⟩ := may_acknowledge_total inst laws config s inv p hp key hklen k
    cases b with
    | true =>
      obtain ⟨⟨o2, s1, out1⟩, ha, hnone⟩ := acknowledge_total inst laws s config inv hprem hjsl
        (ip iface) hpoolOf hid k hrk hkr
      cases o2 with
      | some _ => exact ⟨_, .asked ask (.acked hb ha)⟩
      | none =>
        obtain ⟨hs1, hlen1⟩ := hnone rfl
        simp only at hs1 hlen1
        subst hs1
        obtain ⟨b2, hb2⟩ := should_nak_total inst laws config s1 inv p hp key hklen k
        cases b2 with
        | true =>
          obtain ⟨⟨o, out2⟩, hn⟩ := nak_total inst s1 config
            { hprem with room := by rw [hlen1]; exact hroom } hjsl
          exact ⟨_, .asked ask (.unacked_nak hb ha hb2 hn)⟩
        | false => exact ⟨_, .asked ask (.unacked_silent hb ha hb2)⟩
    | false =>
      obtain ⟨b1, hb1⟩ := should_nak_total inst laws config s inv p hp key hklen k
      cases b1 with
      | true =>
        obtain ⟨⟨o, out1⟩, hn⟩ := nak_total inst s config hprem hjsl
        exact ⟨_, .asked ask (.nak hb hb1 hn)⟩
      | false => exact ⟨_, .asked ask (.silent hb hb1)⟩
  obtain ⟨x, hx⟩ := tail
  cases hsid : r.server_id with
  | Absent => exact ⟨_, (eff _).2 (.absent hlong hjsl hkey hsid hx)⟩
  | Invalid => exact ⟨_, (eff _).2 (.invalid hlong hjsl hkey hsid)⟩
  | Valid chosen =>
    obtain ⟨ob, hob, -⟩ := DhcpServerConfigR.own_address_spec config.pools chosen
    cases ob with
    | true => exact ⟨_, (eff _).2 (.chosen hlong hjsl hkey hsid hob hx)⟩
    | false =>
      obtain ⟨s1, hs1⟩ := forget_offer_total inst laws s config inv.olen
        (fun o ho => (inv.offers o ho).key) inv.placesGeom inv.placesCounts key hklen
      exact ⟨_, (eff _).2 (.declined hlong hjsl hkey hsid hob hs1)⟩

end DhcpServerTotalRequest
