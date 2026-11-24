import DhcpEngineServerGrantMax
import DhcpEngineServerGrantDest
import DhcpEngineServerInformReply

section

/-! # The options of an offer or acknowledgement (`receive::grant_options`)

`grant_options_spec`: when `grant_options` succeeds, the draft holds the
message type and server identifier, the lease time and the chosen timers
(`lease_options_spec`), the client identifier and message, then the
parameters (`paramList`), and `usable` accepted the address under the
draft's mask. `gItems` are the options before the parameters; `gitems_codes`,
`gitems_nodup` and `gitems_none` say which codes they hold. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerReplyMsg DhcpServerChoice DhcpServerParams
  DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose DhcpServerLease
  DhcpServerGrantDest

namespace DhcpServerGrantItems

/-- The options of an offer or acknowledgement before its parameters. -/
def gItems (answer : server.reply.Answer) (w : List U8) (lease : Duration) (t1 t2 : Option Duration)
    (r : server.request.Request) : List (U8 × List U8) :=
  [(53#u8, [typeOctet answer]), (54#u8, w), (51#u8, durL lease)] ++ tItem 58#u8 t1 ++
    tItem 59#u8 t2 ++ closingItems r answer

theorem gitems_codes (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (x : U8 × List U8)
    (hx : x ∈ gItems answer w lease t1 t2 r) :
    x.1 = 53#u8 ∨ x.1 = 54#u8 ∨ x.1 = 51#u8 ∨ x.1 = 58#u8 ∨ x.1 = 59#u8 ∨
      (x.1 = 61#u8 ∧ r.client_id.present = true) ∨ x.1 = 56#u8 := by
  have hx' : x.1 ∈ (gItems answer w lease t1 t2 r).map Prod.fst := List.mem_map_of_mem hx
  unfold gItems closingItems tItem at hx'
  cases t1 <;> cases t2 <;> cases hp : r.client_id.present <;> simp [hp] at hx' ⊢ <;> tauto

theorem gitems_nodup (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) :
    ((gItems answer w lease t1 t2 r).map Prod.fst).Nodup := by
  unfold gItems closingItems tItem
  cases t1 <;> cases t2 <;> cases r.client_id.present <;>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Bool.false_eq_true, ↓reduceIte] <;> decide

theorem gitems_none (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (t : UInt8)
    (h : t ≠ 51 ∧ t ≠ 53 ∧ t ≠ 54 ∧ t ≠ 56 ∧ t ≠ 58 ∧ t ≠ 59 ∧ t ≠ 61) :
    optsOf (gItems answer w lease t1 t2 r) t = none := by
  apply optsOf_none
  intro x hx hxt
  obtain ⟨h51, h53, h54, h56, h58, h59, h61⟩ := h
  rcases gitems_codes answer w lease t1 t2 r x hx with e | e | e | e | e | ⟨e, -⟩ | e <;>
    rw [e] at hxt <;> exact absurd hxt.symm (by assumption)

/-- `grant_options`: the options of an offer or acknowledgement. -/
theorem grant_options_spec {c p k r prm m net binding} (h : Sel c p k r prm m net binding)
    (d : server.select.Draft) (hd : DraftOk d) (answer : server.reply.Answer)
    (gr : server.receive.Grant) (hl : gr.lease ≠ .Seconds 0#u32)
    (hp1 : WireOpt (c.pools.val[p.val]'h.pool).renewal_time)
    (hp2 : WireOpt (c.pools.val[p.val]'h.pool).rebinding_time) :
    ∃ b d', server.receive.grant_options d ⟨c, p, k, r, prm⟩ answer gr = ok (b, d') ∧
      DraftOk d' ∧
      (b = true → ∃ w c1 c2 a1 b1 o,
        octs w = DhcpHostDefaults.wordBytes (ip (c.pools.val[p.val]'h.pool).server_address) ∧
        LeaseOk c binding net m gr.lease c1 c2 a1 b1 ∧
        itemsOf d' = itemsOf d ++ gItems answer w gr.lease (pickT c1 a1.value)
          (pickT c2 b1.value) r ++ paramList ⟨c, p, k, r, prm⟩ 1 ∧
        server.receive.draft_mask d' = ok o ∧ usable gr.address o = ok true) := by
  unfold server.receive.grant_options
  rw [DhcpEncode.slice_idx _ _ h.pool, bind_ok]
  obtain ⟨b1, d1, hc1, hd1, hi1, -⟩ := controls_spec d answer (c.pools.val[p.val]'h.pool).server_address hd
  rw [bind_pair _ b1 d1 _ hc1]
  cases b1
  · exact ⟨false, d1, rfl, hd1, fun h => by cases h⟩
  obtain ⟨w, hw, hi1⟩ := hi1 rfl
  simp only [↓reduceIte]
  obtain ⟨b2, d2, hc2, hd2, hi2⟩ := lease_options_spec h d1 hd1 gr.lease _ hl hp1 hp2
  rw [bind_pair _ b2 d2 _ hc2]
  cases b2
  · exact ⟨false, d2, rfl, hd2, fun h => by cases h⟩
  obtain ⟨c1, c2, a1, bb1, hok, hi2⟩ := hi2 rfl
  simp only [↓reduceIte]
  obtain ⟨b3, d3, hc3, hd3, hi3, -⟩ := closing_spec d2 r answer hd2 h.req.clientIdLen
  rw [bind_pair _ b3 d3 _ hc3]
  cases b3
  · exact ⟨false, d3, rfl, hd3, fun h => by cases h⟩
  simp only [↓reduceIte]
  have hi3 := hi3 rfl
  obtain ⟨b4, d4, hc4, hd4, hi4, -⟩ := parameters_spec h d3 hd3
  rw [bind_pair _ b4 d4 _ hc4]
  cases b4
  · exact ⟨false, d4, rfl, hd4, fun h => by cases h⟩
  simp only [↓reduceIte]
  have hi4 := hi4 rfl
  obtain ⟨o, ho, -, -⟩ := draft_mask_spec d4 hd4
  rw [ho, bind_ok]
  rw [DhcpEngineValues.usable_spec, bind_ok]
  refine ⟨_, d4, rfl, hd4, fun hu => ⟨w, c1, c2, a1, bb1, o, hw, hok, ?_, ho, ?_⟩⟩
  · rw [hi4, hi3, hi2, hi1]
    simp [gItems]
  · rw [DhcpEngineValues.usable_spec, hu]

end DhcpServerGrantItems

end

section

/-! # `grant`: the DHCPOFFER and the DHCPACK to a DHCPREQUEST

`grant_spec`: a reply `grant` returns meets `ServerReplyOk` over the
client's binding, carries the address and the lease, and the parameters it
returns record every configuration parameter it carries. It needs the
binding's parameters to hold configuration codes only, and a lease other
than `Seconds 0xffffffff`, which the wire reads as infinity. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerReplyMsg DhcpServerReplyCfg
  DhcpServerChoice DhcpServerParams DhcpServerInformFacts DhcpServerStep DhcpServerNak
  DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose DhcpServerLease
  DhcpServerGrantDest DhcpServerGrantItems DhcpServerGrantMax DhcpServerGrantWant
  DhcpServerRecorded

namespace DhcpServerGrant

/-- The selection an offer or acknowledgement is made from: the client's binding. -/
theorem sel_of_grant {c p k r m rx out} {prm : server.Params} {B : Option Dhcp.Binding}
    (hp : ReplyPremises c p k r m rx out)
    (hbind : ∀ code, (B.bind fun b => b.params code) = paramsOf prm code)
    (hcount : prm.count.val ≤ 154)
    (hstored : ∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) :
    Sel c p k r prm m (Dhcp.netOf m rx) B where
  cfg := cfg_of_sound c hp.sound
  pool := hp.pool
  net := by
    show subnetOf c.pools.val (Dhcp.netOf m rx) = _
    simp [subnetOf, hp.poolOf, List.getElem?_eq_getElem hp.pool]
  key := hp.key
  keyLen := hp.keyLen
  req := hp.req
  requests := hp.requests
  bind := hbind
  count := hcount
  stored := hstored

/-- `ServerSendMust` of an offer or acknowledgement, from its fields. -/
theorem send_must (self : Dhcp.IPv4 → Prop) (s : Dhcp.ServerSend) (mm m : Dhcp.Message)
    (hs : s = .offer m ∨ s = .ackRequest m) (htype : m.msgType = some s.reqType)
    (hop : mm.op = .bootReply) (hht : mm.htype = m.htype) (hhl : mm.hlen = m.hlen)
    (hho : mm.hops = 0) (hxid : mm.xid = m.xid) (hse : mm.secs = 0)
    (hci : s = .offer m → mm.ciaddr = 0) (hci2 : s = .ackRequest m → mm.ciaddr = m.ciaddr)
    (hyi : s = .ackRequest m → m.requestAddr = some mm.yiaddr)
    (hres : mm.reservedFlags = 0) (hbr : mm.broadcast = m.broadcast)
    (hgi : mm.giaddr = m.giaddr) (hch : mm.chaddr = m.chaddr) (hmt : mm.msgType = some s.type)
    (hmust : ∀ c, (Dhcp.serverOptionRule s c).mustHold (mm.has c))
    (hcid : ∀ id, m.opts 61 = some id → mm.opts 61 = some id)
    (hsid : ∃ a, mm.serverId = some a ∧ self a) (h51 : (mm.durationOpt 51).isSome = true) :
    Dhcp.ServerSendMust self s mm := by
  rcases hs with rfl | rfl
  · exact ⟨htype, hop, hht, hhl, hho, hxid, hse, hci rfl, trivial, Or.inl hres,
      by simp [Dhcp.ServerSend.req, hbr], hgi, hch, hmt, hmust, hcid, hsid, h51⟩
  · exact ⟨htype, hop, hht, hhl, hho, hxid, hse, Or.inl (hci2 rfl), hyi rfl, Or.inl hres,
      by simp [Dhcp.ServerSend.req, hbr], hgi, hch, hmt, hmust, hcid, hsid, h51⟩

/-- A binding's parameters a server keeps: configuration codes, each value
one option. -/
theorem binding_facts (prm : server.Params) (B : Option Dhcp.Binding)
    (hbind : ∀ code, (B.bind fun b => b.params code) = paramsOf prm code)
    (hcodes : ∀ e ∈ prm.entries.val.take prm.count.val, Dhcp.isConfigParam (oct e.code) = true) :
    (∀ t, (B.bind (fun b => b.params t)).isSome = true → Dhcp.isConfigParam t = true) ∧
      (∀ t v, B.bind (fun b => b.params t) = some v → v.length ≤ 255) := by
  refine ⟨fun t ht => ?_, fun t v hv => ?_⟩
  · rw [hbind] at ht
    unfold paramsOf at ht
    rw [Option.isSome_map] at ht
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht
    have hc := List.find?_some he
    simp only [beq_iff_eq] at hc
    rw [← hc]
    exact hcodes e (List.mem_of_find?_eq_some he)
  · rw [hbind] at hv
    unfold paramsOf at hv
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hv
    have := e.length.hBounds
    simp only [UScalarTy.numBits] at this
    simp [octs]
    omega

end DhcpServerGrant

end

section

/-! # `grant` meets `ServerReplyOk`

`grant_spec`: `GrantContract`'s conclusion, from its premises and two more:
the binding's parameters hold configuration codes only (`hcodes`), and the
lease is not `Seconds 0xffffffff` (`hwire`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerReplyMsg DhcpServerReplyCfg
  DhcpServerChoice DhcpServerParams DhcpServerInformFacts DhcpServerStep DhcpServerNak
  DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose DhcpServerLease
  DhcpServerGrantDest DhcpServerGrantItems DhcpServerGrantMax DhcpServerGrantWant
  DhcpServerRecorded DhcpServerGrant DhcpServerInformReply

namespace DhcpServerGrantReply

theorem oct51 : oct 51#u8 = 51 := rfl
theorem oct58 : oct 58#u8 = 58 := rfl
theorem oct59 : oct 59#u8 = 59 := rfl
theorem oct1 : oct 1#u8 = 1 := rfl

/-- A timer option of the reply. -/
theorem timer_opt (l : List (U8 × List U8)) (code : U8) (t : Option Duration)
    (hl : ∀ x ∈ l, x.1 ≠ code) (pre : List (U8 × List U8)) (hpre : ∀ x ∈ pre, x.1 ≠ code) :
    optsOf (pre ++ (tItem code t ++ l)) (oct code) = t.map durBytes := by
  rw [optsOf_append, optsOf_append,
    optsOf_none pre _ (fun x hx he => hpre x hx (oct_inj he)), Option.none_or]
  cases t with
  | none =>
    simp only [tItem, Option.map_none]
    rw [optsOf_nil, Option.none_or, optsOf_none l _ (fun x hx he => hl x hx (oct_inj he))]
  | some v =>
    simp only [tItem, Option.map_some]
    rw [optsOf_cons, ite_t _ _ rfl, Option.some_or]
    obtain ⟨-, -, -, hv⟩ := durL_spec v
    rw [hv]

theorem octs_durL (v : Duration) : octs (durL v) = durBytes v := by
  obtain ⟨_, _, _, h⟩ := durL_spec v
  exact h

theorem octs_one (x : U8) : octs [x] = [oct x] := rfl

/-- The options before the parameters, looked up. -/
theorem gopts (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) :
    optsOf (gItems answer w lease t1 t2 r) 53 = some [oct (typeOctet answer)] ∧
    optsOf (gItems answer w lease t1 t2 r) 54 = some (octs w) ∧
    optsOf (gItems answer w lease t1 t2 r) 51 = some (durBytes lease) ∧
    optsOf (gItems answer w lease t1 t2 r) 58 = t1.map durBytes ∧
    optsOf (gItems answer w lease t1 t2 r) 59 = t2.map durBytes ∧
    optsOf (gItems answer w lease t1 t2 r) 61 = (if r.client_id.present = true then
      some (octs (r.client_id.bytes.val.take r.client_id.length.val)) else none) := by
  cases t1 <;> cases t2 <;> cases hp : r.client_id.present <;>
    simp [gItems, tItem, closingItems, optsOf_cons, optsOf_nil, oct53, oct54,
      oct51, oct58, oct59, oct56, oct61, octs_durL, hp, octs_one]

/-- What an option before the parameters is. -/
theorem mem_gitems (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (x : U8 × List U8)
    (hx : x ∈ gItems answer w lease t1 t2 r) :
    x = (53#u8, [typeOctet answer]) ∨ x = (54#u8, w) ∨ x = (51#u8, durL lease) ∨
      (∃ v, t1 = some v ∧ x = (58#u8, durL v)) ∨ (∃ v, t2 = some v ∧ x = (59#u8, durL v)) ∨
      (r.client_id.present = true ∧
        x = (61#u8, r.client_id.bytes.val.take r.client_id.length.val)) ∨
      x = (56#u8, msgText answer) := by
  simp only [gItems, closingItems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    at hx
  rcases hx with (((h | h | h) | h) | h) | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · cases t1 with
    | none => simp [tItem] at h
    | some v => simp only [tItem, List.mem_cons, List.not_mem_nil, or_false] at h
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, h⟩)))
  · cases t2 with
    | none => simp [tItem] at h
    | some v => simp only [tItem, List.mem_cons, List.not_mem_nil, or_false] at h
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, h⟩))))
  · cases hp : r.client_id.present
    · simp [hp] at h
    · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The reply an answer sends. -/
def sendOf : server.reply.Answer → Dhcp.Message → Dhcp.ServerSend
  | .Offer, m => .offer m
  | _, m => .ackRequest m

/-- The reply `grant` builds: `GrantContract`'s conclusion. -/
theorem grant_spec (c : server.config.Config) (p : Usize) (k : server.Key)
    (r : server.request.Request) (prm : server.Params) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (db : Dhcp.ServerDb) (answer : server.reply.Answer) (address : U32) (lease : Duration)
    (out : Slice U8) (len : Usize) (dest : server.Dest) (params : server.Params) (out' : Slice U8)
    (hp : ReplyPremises c p k r m rx out)
    (hbind : ∀ code, ((db.binding ((specCfg c).key m rx)).bind fun b => b.params code) =
      paramsOf prm code)
    (hcount : prm.count.val ≤ 154)
    (hstored : ∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308)
    (hcodes : ∀ e ∈ prm.entries.val.take prm.count.val, Dhcp.isConfigParam (oct e.code) = true)
    (hl0 : lease ≠ .Seconds 0#u32) (hwire : lease ≠ .Seconds 4294967295#u32)
    (hans : (answer = .Offer ∧ m.msgType = some .discover) ∨
      (answer = .Ack ∧ m.msgType = some .request ∧ m.requestAddr = some (ip address)))
    (h : server.receive.grant ⟨c, p, k, r, prm⟩ answer address lease out =
      ok (some (len, dest, params), out')) :
    let b := octs (out'.val.take len.val)
    ReplyFacts c rx db m (sendOf answer m) len dest out' ∧
    (msgOf b).yiaddr = ip address ∧ (msgOf b).durationOpt 51 = some (durOf lease) ∧
    (∀ code v, Dhcp.isConfigParam code = true → (msgOf b).opts code = some v →
      paramsOf params code = some v) ∧
    params.count.val ≤ 154 ∧
    (∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308) := by
  intro b
  generalize hsd : sendOf answer m = s
  have hfacts : (answer = .Offer ∧ s = .offer m ∧ m.msgType = some .discover) ∨
      (answer = .Ack ∧ s = .ackRequest m ∧ m.msgType = some .request ∧
        m.requestAddr = some (ip address)) := by
    rcases hans with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl ⟨rfl, hsd.symm, h1⟩
    · exact Or.inr ⟨rfl, hsd.symm, h1, h2⟩
  have hs : s = .offer m ∨ s = .ackRequest m := by
    rcases hfacts with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hans' : answer = .Offer ∨ answer = .Ack := by
    rcases hfacts with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hsreq : s.req = m := by rcases hs with rfl | rfl <;> rfl
  have hnak : isNak answer = false := by rcases hans' with rfl | rfl <;> rfl
  have hnotnak : ∀ q, s ≠ .nak q := by
    intro q he; rcases hs with h1 | h1 <;> rw [h1] at he <;> cases he
  have hpool := hp.pool
  have hreq := hp.req
  generalize hB : db.binding ((specCfg c).key m rx) = B at hbind
  have hsel : Sel c p k r prm m (Dhcp.netOf m rx) B := sel_of_grant hp hbind hcount hstored
  have hcfg := hsel.cfg
  obtain ⟨hBc, hBl⟩ := binding_facts prm B hbind hcodes
  have hmem : c.pools.val[p.val]'hpool ∈ c.pools.val := List.getElem_mem hpool
  have hpoolOf : poolAt c.pools.val (Dhcp.netOf m rx) = some (c.pools.val[p.val]'hpool) := by
    rw [hp.poolOf, List.getElem?_eq_getElem hpool]
  have hpo := (DhcpServerSound.sound_pools c hp.sound).1 p.val hpool
  have hp1 : WireOpt (c.pools.val[p.val]'hpool).renewal_time := by
    intro d hd
    cases d with
    | Seconds n => exact hpo.renewal n hd
    | Infinity => trivial
  have hp2 : WireOpt (c.pools.val[p.val]'hpool).rebinding_time := by
    intro d hd
    cases d with
    | Seconds n => exact hpo.rebinding n hd
    | Infinity => trivial
  have hlw : Wire lease := by
    cases lease with
    | Infinity => trivial
    | Seconds n =>
      show n.val < 4294967295
      have := DhcpEngineValues.u32_lt n
      have hne : n.val ≠ 4294967295 := fun he => hwire (by
        congr 1; exact UScalar.eq_of_val_eq (by rw [he]; rfl))
      omega
  -- the draft
  unfold server.receive.grant at h
  obtain ⟨d0, hd0, hok0, hi0⟩ := new_spec
  rw [hd0, bind_ok] at h
  obtain ⟨bg, d4, hgo, hd4, hgi⟩ := grant_options_spec hsel d0 hok0 answer ⟨address, lease⟩ hl0
    hp1 hp2
  rw [bind_pair _ bg d4 _ hgo] at h
  cases bg
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨w, c1, c2, a1, b1, o, hw, hlok, hitems, hmask, husable⟩ := hgi rfl
  rw [hi0, List.nil_append] at hitems
  generalize hT1 : pickT c1 a1.value = T1 at hitems
  generalize hT2 : pickT c2 b1.value = T2 at hitems
  -- the codes
  have hparam_sel : ∀ x ∈ paramList ⟨c, p, k, r, prm⟩ 1, selected x.1 = true :=
    fun x hx => (paramList_mem ⟨c, p, k, r, prm⟩ _ 1 rfl x hx).2.2.1
  have hall : ((gItems answer w lease T1 T2 r ++ paramList ⟨c, p, k, r, prm⟩ 1).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨gitems_nodup answer w lease T1 T2 r, paramList_nodup ⟨c, p, k, r, prm⟩ _ 1 rfl, ?_⟩
    intro a ha b' hb hab
    subst hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hb
    have hr := selected_range _ (hparam_sel y hy)
    rw [hyx] at hr
    rcases gitems_codes answer w lease T1 T2 r x hx with e | e | e | e | e | ⟨e, -⟩ | e <;>
      rw [e] at hr <;> simp at hr
  have hnd : ((itemsOf d4).map Prod.fst).Nodup := by rw [hitems]; exact hall
  -- the recorded parameters
  obtain ⟨P0, hP0, h⟩ := DhcpEncode.bind_eq_ok h
  cases P0 with
  | none => simp at h
  | some P =>
  dsimp only at h
  have hlen : ∀ x ∈ itemsOf d4, Dhcp.isConfigParam (oct x.1) = true → x.2.length ≤ 255 := by
    intro x hx hc
    rw [hitems] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases mem_gitems answer w lease T1 T2 r x hx with e | e | e | ⟨v, -, e⟩ | ⟨v, -, e⟩ |
          ⟨-, e⟩ | e <;> subst e
      · exact absurd hc (by dsimp only; decide)
      · exact absurd hc (by dsimp only; decide)
      · exact absurd hc (by dsimp only; decide)
      · simp [durL_length]
      · simp [durL_length]
      · exact absurd hc (by dsimp only; decide)
      · exact absurd hc (by dsimp only; decide)
    · have hm := paramList_mem ⟨c, p, k, r, prm⟩ _ 1 rfl x hx
      obtain ⟨pk, hpk, -, hpb⟩ := choice_spec hsel x.1
      rw [pickOf_eq _ _ pk hpk] at hm
      rw [hm.2.2.2, Option.map_some] at hpb
      have := want_len c hcfg B (Dhcp.netOf m rx) m hBl (oct x.1) (octs x.2) hpb.symm
      simpa [octs] using this
  obtain ⟨hPc, hPe, hPi⟩ := recorded_spec d4 hd4 hlen P hP0
  -- the encoding
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec c r answer address
  rw [hfx, bind_ok] at h
  obtain ⟨⟨eo, d5, out1⟩, henc, h⟩ := DhcpEncode.bind_eq_ok h
  cases eo with
  | none =>
    change ok (none, out1) = ok (some (len, dest, params), out') at h
    simp at h
  | some n =>
  change Std.bind (Slice.index_usize c.pools p) (fun p1 => Std.bind
      (server.reply.destination c r answer address p1.server_address)
      (fun d => ok (some (n, d, P), out1))) = ok (some (len, dest, params), out') at h
  rw [DhcpEncode.slice_idx _ _ hpool, bind_ok] at h
  obtain ⟨hn548, hnle, hconf, hbo⟩ :=
    encode_spec c r answer fx d4 out n d5 out1 hd4 hnd hp.room hreq.prlLen hfxs.1 henc
  obtain ⟨hop, hht, hhl, hho, hxid, hse, hgi, hch, hres, hyi, hci', -, hbr⟩ :=
    header_facts c r answer address fx m hreq (snameOf c answer) (fileOf c answer) (itemsOf d4) hfxs
  obtain ⟨dst, hdst, hsrc, hrdo⟩ := destination_spec c r answer address
    (c.pools.val[p.val]'hpool).server_address m
    (replyMsg fx (snameOf c answer) (fileOf c answer) (itemsOf d4)) s hreq hs hans' hyi
  rw [hdst, bind_ok] at h
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  -- the message
  generalize hmm : replyMsg fx (snameOf c answer) (fileOf c answer) (itemsOf d4) = mm at *
  have hmsg : msgOf b = mm := msgOf_of_conforms b mm hconf
  have hopts : mm.opts = optsOf (gItems answer w lease T1 T2 r ++ paramList ⟨c, p, k, r, prm⟩ 1) := by
    rw [← hmm, ← hitems]; rfl
  have hparam_range : ∀ x ∈ paramList ⟨c, p, k, r, prm⟩ 1, x.1.val < 50 ∨ 61 < x.1.val :=
    fun x hx => (selected_range _ (hparam_sel x hx)).2.2
  have hG : ∀ t : UInt8, 50 ≤ t.toNat → t.toNat ≤ 61 →
      mm.opts t = optsOf (gItems answer w lease T1 T2 r) t := by
    intro t h1 h2
    rw [hopts, optsOf_append, optsOf_none (paramList ⟨c, p, k, r, prm⟩ 1) t (fun x hx he => by
      have := hparam_range x hx
      have hv : t.toNat = x.1.val := by rw [← he]; rfl
      omega), Option.or_none]
  obtain ⟨g53, g54, g51, g58, g59, g61⟩ := gopts answer w lease T1 T2 r
  have h53 : mm.opts 53 = some [oct (typeOctet answer)] := by rw [hG 53 (by decide) (by decide), g53]
  have h54 : mm.opts 54 = some (octs w) := by rw [hG 54 (by decide) (by decide), g54]
  have h51 : mm.opts 51 = some (durBytes lease) := by rw [hG 51 (by decide) (by decide), g51]
  have h58 : mm.opts 58 = T1.map durBytes := by rw [hG 58 (by decide) (by decide), g58]
  have h59 : mm.opts 59 = T2.map durBytes := by rw [hG 59 (by decide) (by decide), g59]
  have h61 : mm.opts 61 = (if r.client_id.present = true then
      some (octs (r.client_id.bytes.val.take r.client_id.length.val)) else none) := by
    rw [hG 61 (by decide) (by decide), g61]
  have hd51 : mm.durationOpt 51 = some (durOf lease) := durOpt_of mm 51 lease rfl h51 hlw
  obtain ⟨⟨t1, hta⟩, ⟨t2, htb⟩, hfit, hbest⟩ := hlok
  have hd58 : mm.durationOpt 58 = T1.map durOf := by
    cases hv : T1 with
    | none => rw [hv] at h58; exact durOpt_none mm 58 h58
    | some v =>
      rw [hv] at h58
      have hav := (DhcpServerGrantParams.pickT_some (hT1.trans hv)).2
      exact durOpt_of mm 58 v rfl h58 (hta.wire v hav)
  have hd59 : mm.durationOpt 59 = T2.map durOf := by
    cases hv : T2 with
    | none => rw [hv] at h59; exact durOpt_none mm 59 h59
    | some v =>
      rw [hv] at h59
      have hbv := (DhcpServerGrantParams.pickT_some (hT2.trans hv)).2
      exact durOpt_of mm 59 v rfl h59 (htb.wire v hbv)
  have htimes : Dhcp.ServerTimesMust mm := by
    refine (times_iff mm lease T1 T2 hd51 hd58 hd59).2 ?_
    simp only [fitB, Bool.and_eq_true] at hfit
    rw [← hT1, ← hT2]
    exact hfit.2
  -- the chosen values
  have hrest : ∀ t : UInt8, t ≠ 58 → t ≠ 59 → Dhcp.isConfigParam t = true →
      mm.opts t = wantOf c B (Dhcp.netOf m rx) m t := by
    intro t h58n h59n hct
    have hr := isConfigParam_range t hct (fun he => h58n (by
      rw [ofNat_toNat t 58 he (by omega)]; rfl)) (fun he => h59n (by
      rw [ofNat_toNat t 59 he (by omega)]; rfl))
    have hne : t ≠ 51 ∧ t ≠ 53 ∧ t ≠ 54 ∧ t ≠ 56 ∧ t ≠ 58 ∧ t ≠ 59 ∧ t ≠ 61 := by
      refine ⟨?_, ?_, ?_, ?_, h58n, h59n, ?_⟩ <;> intro he <;> subst he <;> simp at hr
    rw [hopts, optsOf_append, gitems_none answer w lease T1 T2 r t hne, Option.none_or,
      params_opts_all]
    have hs : selected (DhcpRead.toW t) = true := by
      simp only [selected, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨⟨hct, fun he => h58n ?_⟩, fun he => h59n ?_⟩
      · have := congrArg oct he; exact this
      · have := congrArg oct he; exact this
    rw [ite_t _ _ hs]
    obtain ⟨pk, hpk, -, hpb⟩ := choice_spec hsel (DhcpRead.toW t)
    rw [pickOf_eq _ _ pk hpk]
    exact hpb
  have hpm : Dhcp.ServerParamsMust (selfOf c) (wantOf c B (Dhcp.netOf m rx) m) s mm := by
    refine params_must (selfOf c) _ s ?_ mm lease a1 b1 c1 c2 t1 t2
      (fun t ht => want_cfg c hcfg B _ m hBc t ht) hrest (by rw [h58, hT1]) (by rw [h59, hT2])
      (by rw [hsreq]; exact hta) (by rw [hsreq]; exact htb) hd51 hbest
    rcases hs with h1 | h1
    · exact Or.inl ⟨m, h1⟩
    · exact Or.inr ⟨m, h1⟩
  -- the message type, server identifier, route and size
  have hsid : mm.serverId = some (ip (c.pools.val[p.val]'hpool).server_address) :=
    serverId_of mm w _ h54 hw
  have hmt : mm.msgType = some s.type := msgType_of mm (typeOctet answer) s.type h53 (by
    rcases hfacts with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl)
  have hbl : b.length = n.val := by
    show (octs (out1.val.take n.val)).length = n.val
    simp [octs]; omega
  obtain ⟨hdsize, hsize, hsrc', hreach⟩ := common_facts c _ hmem m rx hpoolOf hreq.maxSize dst hsrc b
    (by omega) mm hsid
  -- the address
  obtain ⟨o', ho', hn', hs'⟩ := draft_mask_spec d4 hd4
  rw [hmask, Result.ok.injEq] at ho'
  have hopt : ∀ t, optsOf (itemsOf d4) t = mm.opts t := by intro t; rw [hopts, hitems]
  have haddr : Dhcp.ServerAddressMust s mm := by
    have := address_must b mm hconf address o hyi
      (fun h1 => by rw [← hopt] at h1; rw [ho']; exact hn' h1)
      (fun v hv hl => by rw [← hopt] at hv; rw [ho']; exact hs' v hv hl) husable
    rcases hs with rfl | rfl <;> exact this
  -- the option rules
  have hpres : m.has 61 = r.client_id.present := by
    simp only [Dhcp.Message.has, hreq.clientId, octetsOf]
    cases r.client_id.present <;> rfl
  have hin : ∀ x ∈ gItems answer w lease T1 T2 r ++ paramList ⟨c, p, k, r, prm⟩ 1,
      oct x.1 ∈ (gItems answer w lease T1 T2 r ++ paramList ⟨c, p, k, r, prm⟩ 1).map
        (fun q => oct q.1) := fun x hx => List.mem_map.mpr ⟨x, hx, rfl⟩
  have hmust : ∀ t, (Dhcp.serverOptionRule s t).mustHold (mm.has t) := by
    apply mustHold_all s mm _ (has_iff mm _ hopts)
    · intro t ht
      rcases rule_must s t ht with e | e | e | ⟨e, e61⟩
      · rw [ofNat_toNat t 51 e (by omega)]
        exact hin (51#u8, durL lease) (List.mem_append_left _ (by simp [gItems]))
      · rw [ofNat_toNat t 53 e (by omega)]
        exact hin (53#u8, [typeOctet answer]) (List.mem_append_left _ (by simp [gItems]))
      · rw [ofNat_toNat t 54 e (by omega)]
        exact hin (54#u8, w) (List.mem_append_left _ (by simp [gItems]))
      · rw [ofNat_toNat t 61 e (by omega)]
        rw [hsreq, hpres] at e61
        exact hin (61#u8, r.client_id.bytes.val.take r.client_id.length.val)
          (List.mem_append_left _ (by simp [gItems, closingItems, e61]))
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp hx with hx | hx
      · rcases mem_gitems answer w lease T1 T2 r x hx with e | e | e | ⟨v, -, e⟩ | ⟨v, -, e⟩ |
            ⟨e61, e⟩ | e <;> subst e <;> dsimp only
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct53]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct54]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct51]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct58]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct59]
        · have h61 : s.req.has 61 = true := by rw [hsreq, hpres, e61]
          rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct61, h61]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct56]
      · rw [rule_config s hnotnak (oct x.1) (hparam_range x hx)]
        simp
  have hcid : ∀ id, s.req.opts 61 = some id → mm.opts 61 = some id := by
    intro id hid
    rw [hsreq, hreq.clientId] at hid
    unfold octetsOf at hid
    rw [h61]
    split at hid
    · rename_i hpr
      rw [ite_t _ _ hpr]; exact hid
    · cases hid
  have hsend : Dhcp.ServerSendMust (selfOf c) s mm := by
    refine send_must (selfOf c) s mm m hs ?_ hop hht hhl hho hxid hse ?_ ?_ ?_ hres ?_ hgi hch hmt
      hmust (by rw [← hsreq]; exact hcid) ⟨_, hsid, _, hmem, rfl⟩ (by rw [hd51]; rfl)
    · rcases hfacts with ⟨-, rfl, h1⟩ | ⟨-, rfl, h1, -⟩ <;> exact h1
    · intro he
      rw [hci']
      rcases hfacts with ⟨rfl, -⟩ | ⟨-, h1, -⟩
      · rfl
      · rw [h1] at he; cases he
    · intro he
      rw [hci']
      rcases hfacts with ⟨-, h1, -⟩ | ⟨rfl, -⟩
      · rw [h1] at he; cases he
      · rfl
    · intro he
      rcases hfacts with ⟨-, h1, -⟩ | ⟨-, -, -, h2⟩
      · rw [h1] at he; cases he
      · rw [h2, hyi]
    · rw [hbr, hnak]
      cases m.broadcast <;> simp
  -- the reply
  refine ⟨⟨hnle, by rw [hmsg, hmt], ?_⟩, by rw [hmsg]; exact hyi, by rw [hmsg]; exact hd51, ?_,
    hPc, hPe⟩
  · unfold Dhcp.ServerReplyOk
    rw [hmsg]
    have hbt := hbo s (by rw [hsreq]; exact prl_of hreq) (by rw [hsreq]; exact hreq.maxSize)
    rcases hs with rfl | rfl <;>
    · dsimp only
      rw [hB]
      exact ⟨⟨wantOf c B (Dhcp.netOf m rx) m, fun t => wantOf_choices c B _ m t,
        hconf, hsend, htimes, hpm, hbt.1, hbt.2, haddr⟩, hrdo, hdsize, hsize, hsrc', hreach⟩
  · intro code v hc hv
    rw [hmsg] at hv
    rw [recorded_params P (itemsOf d4) hPi code hc, hopt, hv]

/-- `GrantContract` with two more premises: the binding's parameters hold
configuration codes only, and the lease is not `Seconds 0xffffffff`. -/
theorem grant_contract_amended :
    ∀ (c : server.config.Config) (p : Usize) (k : server.Key) (r : server.request.Request)
      (prm : server.Params) (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
      (answer : server.reply.Answer) (address : U32) (lease : Duration) (out : Slice U8)
      (len : Usize) (dest : server.Dest) (params : server.Params) (out' : Slice U8),
      ReplyPremises c p k r m rx out →
      (∀ code, ((db.binding ((specCfg c).key m rx)).bind fun b => b.params code) =
        paramsOf prm code) →
      prm.count.val ≤ 154 →
      (∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) →
      (∀ e ∈ prm.entries.val.take prm.count.val, Dhcp.isConfigParam (oct e.code) = true) →
      lease ≠ .Seconds 0#u32 →
      lease ≠ .Seconds 4294967295#u32 →
      ((answer = .Offer ∧ m.msgType = some .discover) ∨
        (answer = .Ack ∧ m.msgType = some .request ∧ m.requestAddr = some (ip address))) →
      server.receive.grant ⟨c, p, k, r, prm⟩ answer address lease out =
        ok (some (len, dest, params), out') →
      let b := octs (out'.val.take len.val)
      ReplyFacts c rx db m (match answer with | .Offer => .offer m | _ => .ackRequest m)
        len dest out' ∧
      (msgOf b).yiaddr = ip address ∧ (msgOf b).durationOpt 51 = some (durOf lease) ∧
      (∀ code v, Dhcp.isConfigParam code = true → (msgOf b).opts code = some v →
        paramsOf params code = some v) ∧
      params.count.val ≤ 154 ∧
      (∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308) := by
  intro c p k r prm m rx db answer address lease out len dest params out' hp hbind hcount hstored
    hcodes hl0 hwire hans h
  have := grant_spec c p k r prm m rx db answer address lease out len dest params out' hp hbind
    hcount hstored hcodes hl0 hwire hans h
  rcases hans with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact this

end DhcpServerGrantReply

end
