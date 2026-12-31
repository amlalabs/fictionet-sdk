import DhcpEngine.Lemmas.Server.CommitR
import DhcpEngine.Lemmas.Server.Vendor
import DhcpEngine.Lemmas.Server.Retry
import DhcpEngine.Lemmas.Server.OutLen
import DhcpEngine.Effect.Server.Top.ParamsEmpty
import DhcpEngine.Effect.Server.Request.RequestAddress
import DhcpEngine.Lemmas.Server.Quota
import DhcpEngine.Effect.Server.Acknowledge.Acked
import DhcpEngine.Effect.Server.Acknowledge.Acknowledge

/-! # A DHCPACK to a DHCPREQUEST commits the binding

`acknowledge_spec`: `Server::acknowledge` (`crates/engines/dhcp/src/server/acknowledge.rs`)
either changes nothing and answers nothing, or answers with a DHCPACK that
meets `ServerReplyOk` (through `GrantContract`) and commits a binding the
spec's `AckCommits` allows, keeping the invariant, or, to a SELECTING
request whose DHCPACK would carry a configuration parameter in conflict
with the offer the client answers, changes nothing and answers with a
DHCPNAK (through `NakContract`). A DHCPACK to a SELECTING request answers
the client's offer or live lease of the requested address, no configuration
parameter of the two in conflict (RFC 2131 section 3.1 step 4); it holds no
offer it did not hold before. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTableR
  DhcpServerConfigR DhcpServerRequestA DhcpServerRequestB DhcpServerCommitR
open DhcpAddress (num)

namespace DhcpServerAckR

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

theorem request_address_spec (r : server.request.Request) (m : Dhcp.Message) {j : List U8}
    (hr : ReqOf r m j)
    (o : Option U32) (h : server.request.Request.request_address r = ok o) :
    ∀ a, o = some a → m.requestAddr = some (ip a) := by
  intro a ha
  subst ha
  rw [DhcpServerReq.request_address_eq] at h
  unfold Dhcp.Message.requestAddr
  rw [hr.ciaddr]
  by_cases hc : r.header.ciaddr = 0#u32
  · rw [ite_eq_right (by simp [hc])] at h
    have hz : ip r.header.ciaddr = 0 := (ip_eq_zero _).2 hc
    rw [ite_eq_right (by rw [hz]; simp)]
    have hreq := hr.requested
    cases hq : r.requested with
    | Absent =>
      rw [hq] at h
      simp [DhcpServerReq.addressOf] at h
    | Invalid =>
      rw [hq] at h
      simp [DhcpServerReq.addressOf] at h
    | Valid x =>
      rw [hq] at h hreq
      simp only [DhcpServerReq.addressOf, ok.injEq, Option.some.injEq] at h
      subst h
      unfold AddrRel at hreq
      exact hreq.2
  · rw [ite_eq_left (by simp [hc])] at h
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    have hz : ip r.header.ciaddr ≠ 0 := fun h' => hc ((ip_eq_zero _).1 h')
    rw [ite_eq_left hz]

/-- A DHCPREQUEST with a 'ciaddr' asks for it. -/
theorem request_addr_ciaddr (r : server.request.Request) (m : Dhcp.Message) {j : List U8}
    (hr : ReqOf r m j) (a : U32) (hra : m.requestAddr = some (ip a))
    (hc : r.header.ciaddr ≠ 0#u32) : a = r.header.ciaddr := by
  unfold Dhcp.Message.requestAddr at hra
  rw [hr.ciaddr] at hra
  have hz : ip r.header.ciaddr ≠ 0 := fun h' => hc ((ip_eq_zero _).1 h')
  rw [ite_eq_left hz] at hra
  exact (ip_inj _ _).1 (Option.some.inj hra).symm

/-- A DHCPREQUEST with no 'ciaddr' asks for the address option 50 carries. -/
theorem request_addr_requested (r : server.request.Request) (m : Dhcp.Message) {j : List U8}
    (hr : ReqOf r m j) (a a' : U32) (hra : m.requestAddr = some (ip a))
    (hc : r.header.ciaddr = 0#u32) (hq : r.requested = .Valid a') : a = a' := by
  unfold Dhcp.Message.requestAddr at hra
  rw [hr.ciaddr] at hra
  have hz : ip r.header.ciaddr = 0 := (ip_eq_zero _).2 hc
  rw [ite_eq_right (by rw [hz]; simp)] at hra
  have hreq := hr.requested
  rw [hq] at hreq
  unfold AddrRel at hreq
  rw [hreq.2] at hra
  exact (ip_inj _ _).1 (Option.some.inj hra).symm

/-- The client's active binding is its row, when `row` is the row of its key. -/
theorem active_row (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (k : Dhcp.ClientKey) (row : Option Usize)
    (hnone : row = none → (dbOf inst s config).binding k = none)
    (hsome : ∀ j, row = some j → ∃ b, (viewB inst s)[j.val]? = some b ∧
      (dbOf inst s config).binding k = some (bindingOf b))
    (now : Nat) (b : Dhcp.Binding) (h : (dbOf inst s config).active now k = some b) :
    ∃ j x, row = some j ∧ (viewB inst s)[j.val]? = some x ∧ live x now = true ∧
      bindingOf x = b := by
  cases row with
  | none =>
    simp [Dhcp.ServerDb.active, hnone rfl] at h
  | some j =>
    obtain ⟨x, hx, hdb⟩ := hsome j rfl
    rw [active_of _ _ x _ hdb] at h
    by_cases hl : live x now = true
    · rw [ite_eq_left hl] at h
      exact ⟨j, x, rfl, ⟨hx, hl, Option.some.inj h⟩⟩
    · rw [ite_eq_right hl] at h
      cases h

/-- The rows of the table, through the view and the count. -/
theorem rows_get (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (i : Nat) :
    (rowsOf inst s)[i]? = if i < s.bindings_len.val then (viewB inst s)[i]? else none := by
  unfold rowsOf
  rw [List.getElem?_take]

/-- The committed `DHCPACK` witness produced by `acknowledge`. -/
structure AckCommit (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (o : server.Outcome) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (out' : Slice U8) where
  slot : Usize
  len : Usize
  dest : server.Dest
  outcome : o = .Commit slot len dest
  facts : ReplyFacts config rx (dbOf inst s config) m (.ackRequest m) len dest out'
  commits : Dhcp.AckCommits (specCfg config) (dbOf inst s config) (dbOf inst s' config) (nowOf s) rx
      m
    (msgOf (octs (out'.val.take len.val)))
  has_56 : (msgOf (octs (out'.val.take len.val))).has 56 = true
  timers : ∀ want, (specCfg config).SelectOk
      ((dbOf inst s config).binding ((specCfg config).key m rx))
      (Dhcp.netOf m rx) m want →
    Dhcp.TimersReturned (selfOf config) want (.ackRequest m)
      (msgOf (octs (out'.val.take len.val)))
  selection : m.has 54 = true →
    m.requestedIp = some (msgOf (octs (out'.val.take len.val))).yiaddr ∧
    Selection inst config s m rx (msgOf (octs (out'.val.take len.val)))

/-- What `acknowledge` does. -/
structure AckDone (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (o : server.Outcome) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (out' : Slice U8) : Prop
        where
  commit : Nonempty (AckCommit inst s config m rx o s' out')
  inv : Inv inst config s'
  now : s'.now_ms = s.now_ms
  sub : ∀ h ∈ offersOf inst s', h ∈ offersOf inst s

/-- The DHCPNAK `acknowledge` sends in place of a DHCPACK. -/
def AckNak (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (o : server.Outcome) (out' : Slice U8) : Prop :=
  o = .Silent ∨ ∃ len dest, o = .Reply len dest ∧
    ReplyFacts config rx (dbOf inst s config) m (.nak m) len dest out' ∧
    (msgOf (octs (out'.val.take len.val))).has 56 = true

/-- The fields of the binding a DHCPACK commits. -/
structure BindingIs (b : server.Binding) (pool : Usize) (key : server.Key) (hw : server.Hardware)
    (a : U32) (exp : Option U64) (recorded : server.Params) : Prop where
  pool : b.pool = pool
  key : b.key = key
  hardware : b.hardware = hw
  address : num b.address = a
  expires_s : b.expires_s = exp
  state : b.state = server.LeaseState.Live
  params : b.params = recorded

theorem acknowledge_spec (hg : GrantContract) (hn : NakContract inst) (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (hI : Inv inst config s) (r : server.request.Request) (m : Dhcp.Message)
    (rx : Dhcp.IPv4) (pool : Usize) (p : server.config.PoolRow)
    (hpp : config.pools.val[pool.val]? = some p)
    (hnet : poolAt config.pools.val (Dhcp.netOf m rx) = some p)
    (key : server.Key) (out : Slice U8) (j : Slice U8)
    (hj : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j)
    (hRP : ReplyPremises config pool key r j m rx out) (htype : m.msgType = some .request)
    (kind : server.receive.RequestKind)
    (hkind : server.receive.request_kind r = ok (some kind))
    (hk54 : m.has 54 = true → ∃ q a, kind = .Selecting q a)
    (o : Option server.Outcome) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (out' : Slice U8)
    (h : server.acknowledge.State.acknowledge inst s config r pool key kind out = ok (o, s', out'))
        :
    (o = none ∧ s' = s ∧ out'.val.length = out.val.length) ∨
        (∃ oc, o = some oc ∧ AckDone inst s config m rx oc s' out') ∨
      (∃ oc, o = some oc ∧ s' = s ∧ m.has 54 = true ∧ AckNak inst s config m rx oc out') := by
  have hr := hRP.req
  have hp : pool.val < config.pools.val.length := (List.getElem?_eq_some_iff.1 hpp).1
  have hsf := hI.sound
  have hklen := hRP.keyLen
  have hkey : (specCfg config).key m rx = scopedOf config.pools.val pool key :=
    key_of_pool config pool p hpp m rx hnet key hRP.key
  generalize hres : (o, s', out') = res at h
  cases (DhcpServerAck.acknowledge_effect inst s config r pool key kind out _).1 h with
  | no_address _ =>
    simp only [Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | refused _ _ _ =>
    simp only [Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | over_quota _ _ _ _ _ =>
    simp only [Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | no_lease _ _ _ _ _ _ _ =>
    simp only [Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | no_slot _ _ _ _ _ _ _ _ =>
    simp only [Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | @granted a row hw offer lease exp sl prm j' out1 o3 _ g hacked ht =>
          obtain ⟨hw', hhw', hhwlen⟩ := DhcpServerReq.hardware_spec r
          rw [g.hardware] at hhw'
          cases DhcpServerEffect.ok_inj hhw'
          have hoa := g.address
          have hra := request_address_spec r m hr _ hoa a rfl
          have hrow := g.binding
          obtain ⟨row', hrow', hfound⟩ := binding_of_spec inst laws s config hI pool key hp hklen
          rw [hrow] at hrow'
          cases DhcpServerEffect.ok_inj hrow'
          have hrowlen : ∀ j, row = some j → j.val < s.bindings_len.val :=
            fun j hj => (hfound.hit j hj).2.1
          have hrowv : ∀ j, row = some j → j.val < (viewB inst s).length :=
            fun j hj => lt_of_lt_of_le (hrowlen j hj) hI.blen
          obtain ⟨hon, hheld, hgive⟩ := grantable_spec inst laws s config hI pool key row a p hpp
              hklen
            hrowv g.granted
          have hoffer := g.answered
          obtain ⟨offer', hoffer', hofferv⟩ := DhcpServerAnswered.answered_spec inst config laws
            s hI pool key hklen kind
          rw [hoffer] at hoffer'
          cases DhcpServerEffect.ok_inj hoffer'
          have hks := request_kind_spec r kind hkind
          have hoffok : ∀ o, offer = some o → OfferOk config o ∧ r.header.ciaddr = 0#u32 := by
            intro o ho
            obtain ⟨hmem, -, -, ⟨q, a', ⟨hq, -⟩⟩⟩ := hofferv o ho
            subst hq
            exact ⟨hI.offers o hmem, hks.2.2⟩
          have hlf := ack_lease_spec inst laws s config hI r m hr row hrowlen offer
            (fun o ho => (hoffok o ho).1) a lease exp g.leased
          have hslot := slot_spec inst laws s config hI row sl g.slotted
          obtain ⟨prm', hprm, hprm0, hprm1⟩ := params_of_spec inst laws s row hrowv
          rw [g.params] at hprm
          cases DhcpServerEffect.ok_inj hprm
          have hj' := g.joined
          rw [hj] at hj'
          cases DhcpServerEffect.ok_inj hj'
          have hrowok : ∀ j, row = some j → ∃ b, (viewB inst s)[j.val]? = some b ∧
              RowOk config (nowOf s) b := by
            intro j hj
            obtain ⟨_, hjl, x, ⟨hx, _⟩⟩ := hfound.hit j hj
            exact ⟨x, hx, hI.rows x (mem_take_of _ _ _ _ hjl hx)⟩
          obtain ⟨hfnone, hfsome⟩ := db_binding_found inst s config hI _ row hfound
          have hprmdb : ∀ code, (((dbOf inst s config).binding ((specCfg config).key m rx)).bind
              fun b => b.params code) = paramsOf prm code := by
            rw [hkey]
            intro code
            cases row with
            | none =>
              rw [hfnone rfl, hprm0 rfl]
              have hE : server.Params.EMPTY.count.val = 0 := DhcpServerEffect.Params_EMPTY_count
              simp only [Option.bind_none, paramsOf, hE, List.take_zero, List.find?_nil,
                Option.map_none]
            | some j =>
              obtain ⟨_, b, hb, ⟨_, hdb⟩⟩ := hfsome j rfl
              obtain ⟨b', hb', hprmb⟩ := hprm1 j rfl
              rw [hb] at hb'
              cases hb'
              rw [hdb, hprmb]
              rfl
          have hcount : prm.count.val ≤ 154 ∧
              (∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) ∧
              ∀ e ∈ prm.entries.val.take prm.count.val,
                Dhcp.isConfigParam (oct e.code) = true := by
            cases row with
            | none =>
              rw [hprm0 rfl]
              have hE : server.Params.EMPTY.count.val = 0 := DhcpServerEffect.Params_EMPTY_count
              refine ⟨by rw [hE]; omega, fun e he => ?_, fun e he => ?_⟩
              · rw [hE, List.take_zero] at he
                cases he
              · rw [hE, List.take_zero] at he
                cases he
            | some j =>
              obtain ⟨b, hb, hbok⟩ := hrowok j rfl
              obtain ⟨b', hb', hprmb⟩ := hprm1 j rfl
              rw [hb] at hb'
              cases hb'
              rw [hprmb]
              exact ⟨hbok.count, hbok.entries, hbok.codes⟩
          cases o3 with
          | none =>
            cases ht
            have h' := hres.symm
            simp only [Prod.mk.injEq] at h'
            rw [DhcpServerAck.acked_eq] at hacked
            have hl := DhcpServerOutLen.grant_len
              ({ sound := hRP.sound, pool := hRP.pool, req := hRP.req, key := hRP.key,
                 keyLen := hRP.keyLen, requests := hRP.requests, room := hRP.room } :
                DhcpServerTotalGrant.Prem config pool key r j m out)
              hcount.1 hcount.2.1 .Ack a lease hlf.fine.ne_zero _ hacked
            exact Or.inl ⟨h'.1.symm, h'.2.1.symm, by rw [← h'.2.2]; exact hl⟩
          | some res =>
            obtain ⟨len, dest, recorded⟩ := res
            -- the reply
            rw [DhcpServerAck.acked_eq] at hacked
            have hgf : GrantFacts config m rx (dbOf inst s config) .Ack a lease out len dest
                recorded
                out1 :=
              hg _ m rx (dbOf inst s config) .Ack a lease out len dest recorded out1 hacked hRP
                  hprmdb
                hcount.1 hcount.2.1 hcount.2.2 hlf.fine.ne_zero hlf.fine.ne_max
                (Or.inr ⟨rfl, htype, hra⟩)
            have hfacts := hgf.facts
            have hy := hgf.yiaddr
            have hdur := hgf.lease_dur
            have hparams := hgf.params_of_msg
            have hconv := hgf.msg_of_params
            have hrc := hgf.count_le
            have hre := hgf.entries_ok
            have hrk := hgf.codes_ok
            have h56 := hgf.has_56
            have htimes := hgf.timers
            have hglen := hgf.out_len
            have hoff54 : ∀ o, offer = some o → m.has 54 = true := by
              intro o ho
              obtain ⟨-, -, -, ⟨q, a', ⟨hq, -⟩⟩⟩ := hofferv o ho
              have hsv := hr.serverId
              subst hq
              rw [hks.1] at hsv
              unfold AddrRel at hsv
              simp [Dhcp.Message.has, hsv.1]
            have hrowact := active_row inst s config (scopedOf config.pools.val pool key) row
              (fun h => hfnone h) (fun j hj => by
                obtain ⟨_, b, hb, ⟨_, hdb⟩⟩ := hfsome j hj
                exact ⟨b, hb, hdb⟩) (nowOf s)
            -- the binding committed, and the offers after it
            have hle : sl.val ≤ s.bindings_len.val := by
              cases row with
              | some j =>
                rw [hslot.1 j rfl]
                exact le_of_lt (hrowlen j rfl)
              | none =>
                rcases hslot.2 rfl with ⟨he, _⟩ | ⟨hlt, _⟩
                · exact le_of_eq he
                · exact le_of_lt hlt
            have hsl_lt : sl.val < (viewB inst s).length := by
              cases row with
              | some j =>
                rw [hslot.1 j rfl]
                exact lt_of_lt_of_le (hrowlen j rfl) hI.blen
              | none =>
                rcases hslot.2 rfl with ⟨he, hlt⟩ | ⟨hlt, _⟩
                · rw [he]; exact hlt
                · exact lt_of_lt_of_le hlt hI.blen
            have finish : ∀ (q : server.Offer → Bool)
                (s1 s2 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
                (nb : server.Binding), server.acknowledge.State.commit inst s config sl nb = ok s1 →
                BindingIs nb pool key hw a exp recorded →
                s2.now_ms = s1.now_ms →
                s2.bindings_len = s1.bindings_len → s2.declined_len = s1.declined_len →
                s2.bindings = s1.bindings → s2.declined = s1.declined →
                s2.joined = s1.joined →
                s2.declined_outside_max = s1.declined_outside_max →
                s2.heads = s1.heads →
                s2.offers_len.val ≤ (viewO inst s2).length →
                offersOf inst s2 = (offersOf inst s1).filter q →
                PlacesGeom inst s2 config → PlacesCounts inst s2 config →
                (m.has 54 = true →
                  Selection inst config s m rx
                    (msgOf (octs (out1.val.take len.val)))) →
                AckDone inst s config m rx (.Commit sl len dest) s2 out1 := by
              intro q s1 s2 nb hcommit hnb f2now f2blen f2dlen f2b f2decl f2j f2m f2heads
                f2olen f2off f2pg f2pc hheld54
              have hnbk : keyAt config.pools.val nb = scopedOf config.pools.val pool key := by
                show scopedOf config.pools.val nb.pool nb.key = _
                rw [hnb.pool, hnb.key]
              have hbo : bindingOf nb = {
                  addr := ip a
                  expiry := exp.map (·.val)
                  t1 := none
                  t2 := none
                  params := paramsOf recorded
                  released := false } := by
                simp only [bindingOf, hnb.address, hnb.expires_s, hnb.params, hnb.state]
              have hc1 := commit_spec inst laws s config hI sl hle hsl_lt _ s1 hcommit
              have c1now := hc1.now_ms
              have c1olen := hc1.offers_len
              have c1dlen := hc1.declined_len
              have c1off := hc1.offers
              have c1decl := hc1.declined
              have c1j := hc1.joined
              have c1m := hc1.outside_max
              have c1heads := hc1.heads
              have hslv := hc1.slot_lt
              have hview := hc1.view_eq
              have hlen1 := hc1.bindings_len
              have hW1 := commit_written inst s s1 sl _ hslv hview hle hlen1
              have hrows2 : rowsOf inst s2 = rowsOf inst s1 := by
                unfold rowsOf
                rw [f2b, f2blen]
              have hW2 : Written (rowsOf inst s) (rowsOf inst s2) sl.val nb := by
                rw [hrows2]
                exact hW1
              -- the client's key is on no other row; the row taken is the client's or closed
              have hpw := (pairwise_get _ _).1 hI.keys
              have hnew : ∀ (i : Nat) y, i ≠ sl.val → (rowsOf inst s)[i]? = some y →
                  keyAt config.pools.val y ≠ scopedOf config.pools.val pool key := by
                intro i y hi hy hyk
                rw [rows_get] at hy
                by_cases hil : i < s.bindings_len.val
                · rw [ite_eq_left hil] at hy
                  cases row with
                  | none =>
                    obtain ⟨j, hj, _⟩ := hfound.first i y (Nat.zero_le _) hil hy (by simp [hyk])
                    cases hj
                  | some j =>
                    obtain ⟨_, hjl, x, ⟨hx, hpx⟩⟩ := hfound.hit j rfl
                    have hxk : keyAt config.pools.val x = scopedOf config.pools.val pool key := by
                      simpa using hpx
                    have hij : i ≠ j.val := by rw [← hslot.1 j rfl]; exact hi
                    have hyr : (rowsOf inst s)[i]? = some y := by
                      rw [rows_get, ite_eq_left hil, hy]
                    have hxr : (rowsOf inst s)[j.val]? = some x := by
                      rw [rows_get, ite_eq_left hjl, hx]
                    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
                    · exact hpw i j.val y x hlt hyr hxr (hyk.trans hxk.symm)
                    · exact hpw j.val i x y hgt hxr hyr (hxk.trans hyk.symm)
                · rw [ite_eq_right hil] at hy
                  cases hy
              have hold : ∀ y, (rowsOf inst s)[sl.val]? = some y →
                  keyAt config.pools.val y = scopedOf config.pools.val pool key ∨
                    live y (nowOf s) = false := by
                intro y hy
                rw [rows_get] at hy
                cases row with
                | some j =>
                  obtain ⟨_, hjl, x, ⟨hx, hpx⟩⟩ := hfound.hit j rfl
                  rw [hslot.1 j rfl, ite_eq_left hjl, hx] at hy
                  cases hy
                  left
                  simpa using hpx
                | none =>
                  rcases hslot.2 rfl with ⟨he, _⟩ | ⟨hlt, b, hb, hlb⟩
                  · rw [ite_eq_right (by omega)] at hy
                    cases hy
                  · rw [ite_eq_left hlt, hb] at hy
                    cases hy
                    exact Or.inr hlb
              obtain ⟨hdbk, hdbother⟩ := commit_db inst s s2 config hI sl nb
                (scopedOf config.pools.val pool key) hW2 hnbk hnew hold
              rw [hbo] at hdbk
              have hactive : ∀ j b0, row = some j → (viewB inst s)[j.val]? = some b0 →
                  live b0 (nowOf s) = true →
                  (dbOf inst s config).active (nowOf s) (scopedOf config.pools.val pool key) =
                    some (bindingOf b0) := by
                intro j b0 hj hb0 hl0
                obtain ⟨_, b, hb, ⟨_, hdb⟩⟩ := hfsome j hj
                rw [hb] at hb0
                have hbb := Option.some.inj hb0
                subst hbb
                rw [active_of _ _ b _ hdb, hl0]
                rfl
              have hoffers2 : offersOf inst s2 = (offersOf inst s).filter q := by
                rw [f2off]
                unfold offersOf
                rw [c1off, c1olen]
              refine {
                commit := ⟨{
                  slot := sl, len := len, dest := dest, outcome := rfl, facts := hfacts,
                  commits := ?_, has_56 := h56, timers := fun want hw => htimes want hw,
                  selection := fun h54 => ⟨by
                    obtain ⟨q, a', hq⟩ := hk54 h54
                    subst hq
                    have hc : m.ciaddr = 0 := by rw [hr.ciaddr, hks.2.2]; rfl
                    rw [hy]
                    simpa [Dhcp.Message.requestAddr, hc] using hra, hheld54 h54⟩
                }⟩
                inv := ?_
                now := f2now.trans c1now
                sub := fun x hx => ?_
              }
              · unfold Dhcp.AckCommits
                dsimp only
                rw [hkey, hy]
                refine ⟨on_subnet_of config hsf pool p hpp _ hnet a hon, ?_, hgive,
                    ⟨?_, ?_, ?_, ?_⟩⟩
                · rcases hheld with hin | ⟨j, b0, hj, ⟨hb0, hl0, ha0⟩⟩
                  · left
                    refine ⟨p, List.mem_of_getElem? hpp, ?_, ⟨?_, ?_⟩⟩
                    · simp [specCfg, subnetOf, hnet]
                    · rw [ip_toNat]
                      exact hin.1
                    · rw [ip_toNat]
                      exact hin.2
                  · right
                    exact ⟨_, hactive j b0 hj hb0 hl0, by simp [bindingOf, ha0]⟩
                · refine ⟨_, hdbk, rfl, ⟨rfl, hlf.unexpired, ⟨_, hdur, hlf.sent⟩,
                    ⟨fun c v hc hv => hparams c v hc hv, ?_, ?_, ?_⟩⟩⟩
                  · intro hc0 hauth
                    rw [hr.ciaddr] at hc0 hauth
                    have hc0' : r.header.ciaddr ≠ 0#u32 := fun h => hc0 ((ip_eq_zero _).2 h)
                    have haa := request_addr_ciaddr r m hr a hra hc0'
                    rw [← haa] at hauth
                    rcases hlf.held hauth with ⟨j, b0, hj, ⟨hb0, hl0, ha0⟩⟩ | ⟨o, ho⟩
                    · refine ⟨_, hactive j b0 hj hb0 hl0, ?_, ?_⟩
                      · simp [bindingOf, ha0, haa, hr.ciaddr]
                      · simp [bindingOf, hlf.keep hauth j b0 hj hb0 hl0 ha0]
                    · exact absurd (hoffok o ho).2 hc0'
                  · intro hna b hact hba
                    obtain ⟨j, x, hj, ⟨hx, hl, hbx⟩⟩ := hrowact b hact
                    subst hbx
                    have hexp := hlf.keep hna j x hj hx hl ((ip_inj _ _).1 hba)
                    simp [bindingOf, hexp]
                  · intro h54f hna
                    rcases hlf.held hna with ⟨j, b0, hj, ⟨hb0, hl0, ha0⟩⟩ | ⟨o, ho⟩
                    · exact ⟨_, hactive j b0 hj hb0 hl0, by simp [bindingOf, ha0]⟩
                    · exact absurd (hoff54 o ho) (by rw [h54f]; simp)
                · simp only [dbOf, f2decl, c1decl, f2dlen, c1dlen]
                · simp only [dbOf, f2decl, c1decl, f2dlen, c1dlen]
                · exact hdbother
              · have hblen2 : s2.bindings_len.val ≤ (viewB inst s2).length := by
                  have hv2 : viewB inst s2 = viewB inst s1 := by simp only [viewB, f2b]
                  rw [hv2, hview, List.length_set, f2blen, hlen1]
                  split
                  · rename_i he
                    cases row with
                    | some j =>
                      have := hrowlen j rfl
                      rw [← hslot.1 j rfl] at this
                      omega
                    | none =>
                      rcases hslot.2 rfl with ⟨_, hlt⟩ | ⟨hlt, _⟩
                      · omega
                      · omega
                  · exact hI.blen
                exact commit_inv inst s s2 config hI sl _ q hW2
                  (f2now.trans c1now) (f2decl.trans c1decl) (f2dlen.trans c1dlen) (f2j.trans c1j)
                  (f2m.trans c1m) (f2heads.trans c1heads) hblen2 f2olen hoffers2
                  { pool := by rw [hnb.pool]; exact hp
                    key := by rw [hnb.key]; exact hklen
                    hardware := by rw [hnb.hardware]; exact hhwlen
                    count := by rw [hnb.params]; exact hrc
                    entries := by rw [hnb.params]; exact hre
                    codes := by rw [hnb.params]; exact hrk
                    expiry := by rw [hnb.expires_s]; exact hlf.fits
                    vendor := fun hsev v hv =>
                      DhcpServerVendor.reply_enc (selfOf config) (specCfg config) rx
                        (dbOf inst s config) m _ hfacts.2.2
                        (DhcpServerVendor.cfg_enc config hRP.sound hsev)
                        (DhcpServerVendor.db_enc inst config s hI hsev) v
                        (hconv 43 v (by decide) (by rw [hnb.params] at hv; exact hv)) }
                  (by rw [hnbk]; exact hnew) f2pg f2pc
              · rw [hoffers2] at hx
                exact List.mem_of_mem_filter hx
            cases ht with
            | refused =>
              cases hres
              exact Or.inl ⟨rfl, rfl, hglen⟩
            | @fresh len dest recorded s1 s2 hretry hcommit hforget =>
              -- No offer remains. A selecting ACK requires a live binding.
              have h := hres.symm
              simp only [Prod.mk.injEq] at h
              obtain ⟨ho, hs2, hout⟩ := h
              subst ho hs2 hout
              right; left
              refine ⟨_, rfl, ?_⟩
              have hc1 := commit_spec inst laws s config hI sl hle hsl_lt _ s1 hcommit
              have holen1 : s1.offers_len.val ≤ (viewO inst s1).length := by
                simp only [viewO, hc1.offers, hc1.offers_len]
                exact hI.olen
              have hkeys1 : ∀ o ∈ offersOf inst s1, o.key.length.val ≤ 255 := by
                simp only [offersOf, hc1.offers, hc1.offers_len]
                exact fun o ho => (hI.offers o ho).key
              have hf2 := forget_offer_spec inst laws s1 config holen1 hkeys1 hc1.places_geom
                hc1.places_counts key hklen s2 hforget
              refine finish (keepOffer key) s1 s2 _ hcommit (by exact {
                  pool := rfl
                  key := rfl
                  hardware := rfl
                  address := DhcpAddress.num_addr a
                  expires_s := rfl
                  state := rfl
                  params := rfl })
                hf2.now_ms hf2.bindings_len
                hf2.declined_len hf2.bindings hf2.declined hf2.joined hf2.outside_max
                hf2.heads hf2.offers_len_le hf2.offers_eq hf2.places_geom hf2.places_counts
                (fun h54 => ?_)
              obtain ⟨q, a', hq⟩ := hk54 h54
              right
              subst hq
              have ha := request_addr_requested r m hr a a' hra hks.2.2 hks.2.1
              subst a'
              obtain ⟨v, hv, hs⟩ := DhcpServerRetry.retry_spec inst laws s config hI
                (.Selecting q a) row hrowlen prm hRP recorded hrc hre
              rw [hretry] at hv
              obtain ⟨⟨retry⟩, independent⟩ := hs q a rfl (DhcpServerEffect.ok_inj hv).symm
              obtain ⟨_, b1, hb1, ⟨_, hdb⟩⟩ := hfsome retry.index retry.found
              rw [retry.read] at hb1
              cases hb1
              rw [hkey]
              refine ⟨?_, DhcpServerRetry.class_retry independent hparams⟩
              refine ⟨?_, bindingOf retry.binding, ?_, ?_, ?_⟩
              · rw [hy]
                exact DhcpServerRetry.no_offer inst s config hI pool hp key hklen q a hoffer
              · rw [active_of _ _ retry.binding _ hdb, retry.holds.1]
                rfl
              · rw [hy]
                exact congrArg ip retry.holds.2
              · intro c x y hc hx hy'
                exact retry.agrees c x y (hparams c x hc hx) hy'
            | @conflict ofr len dest recorded o5 out2 _ hnak =>
              -- a configuration parameter in conflict with the offer: a DHCPNAK
              have h2 := hres.symm
              simp only [Prod.mk.injEq] at h2
              obtain ⟨ho, hs2, hout⟩ := h2
              subst ho hs2 hout
              right; right
              have hRP1 : ReplyPremises config pool key r j m rx out1 :=
                { hRP with room := by rw [hglen]; exact hRP.room }
              obtain ⟨-, -, -, ⟨q, a', ⟨hq, -⟩⟩⟩ := hofferv ofr rfl
              have hsv := hr.serverId
              subst hq
              rw [hks.1] at hsv
              unfold AddrRel at hsv
              have h54 : m.has 54 = true := by simp [Dhcp.Message.has, hsv.1]
              exact ⟨o5, rfl, rfl, ⟨h54,
                hn config s pool key r j m rx (dbOf inst s config) out1 o5 out2 hj hRP1 htype hnak⟩⟩
            | @answers ofr len dest recorded s1 hcf' hcommit =>
              obtain ⟨hmem, hopool, hokey, ⟨q, a', ⟨hq, ha⟩⟩⟩ := hofferv ofr rfl
              have hok := hI.offers ofr hmem
              obtain ⟨cf, hcf, hcfv⟩ := DhcpServerAnswered.conflicts_spec ofr.params recorded
                (DhcpEffect.durLe (leaseOf ofr.lease_s) lease &&
                  DhcpEffect.durLe lease (leaseOf ofr.lease_s))
                hok.count hok.entries hrc hre
              rw [hcf'] at hcf
              cases DhcpServerEffect.ok_inj hcf
              have h := hres.symm
              simp only [Prod.mk.injEq] at h
              obtain ⟨ho, hs2, hout⟩ := h
              subst ho hs2 hout
              right; left
              refine ⟨_, rfl, ?_⟩
              have hc1 := commit_spec inst laws s config hI sl hle hsl_lt _ s1 hcommit
              refine finish (fun _ => true) s1 s1 _ hcommit (by exact {
                  pool := rfl
                  key := rfl
                  hardware := rfl
                  address := DhcpAddress.num_addr a
                  expires_s := rfl
                  state := rfl
                  params := rfl })
                rfl rfl rfl rfl rfl rfl rfl rfl
                (by simp only [viewO, hc1.offers, hc1.offers_len]; exact hI.olen)
                    (by rw [List.filter_true])
                hc1.places_geom hc1.places_counts
                (fun _ => Or.inl ⟨ofr, hmem, ?_, ?_, ?_⟩)
              · rw [hkey]
                simp [scopedOf, hopool, hokey]
              · subst hq
                rw [ha, hy, request_addr_requested r m hr a a' hra hks.2.2 hks.2.1]
              · intro c v w hc hlease hv hw
                exact (hcfv rfl c w v (fun ht => DhcpServerAnswered.same_lease
                  (Option.some.inj ((hlease ht).symm.trans hdur))) hw (hparams c v hc hv)).symm

end DhcpServerAckR
