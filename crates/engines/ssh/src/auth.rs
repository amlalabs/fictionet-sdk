//! Service requests and user authentication (RFC 4253 section 10, RFC
//! 4252 sections 4-9), and the processing of the oldest received service
//! packet (`SshSpec.process`).

use alloc::vec::Vec;

use crate::engine::{Inbound, PROTOCOL_ERROR, Place, SERVICE_NOT_AVAILABLE, Server};
use crate::names;
use crate::types::{AuthMethod, AuthRequest, Method, Methods, Msg, Notice};
use crate::world::{Accounts, Bytes, Field, World};

/// How many times `m` occurs in `list`.
pub fn count(list: &[Method], m: Method) -> usize {
    let mut found = 0;
    let mut pos = 0;
    while pos < list.len() {
        if list[pos] == m {
            found += 1;
        }
        pos += 1;
    }
    found
}

/// The place of a method among `[Publickey, Password, Hostbased]`.
fn index(m: Method) -> usize {
    match m {
        Method::Publickey => 0,
        Method::Password => 1,
        Method::Hostbased => 2,
    }
}

/// RFC 4252 section 5.1 (`SshSpec.remaining` is empty): every method the
/// plan requires, counted with repeats, is among those completed.
pub fn plan_done(plan: &[Method], completed: &[Method]) -> bool {
    if count(plan, Method::Publickey) > count(completed, Method::Publickey) {
        return false;
    }
    if count(plan, Method::Password) > count(completed, Method::Password) {
        return false;
    }
    count(plan, Method::Hostbased) <= count(completed, Method::Hostbased)
}

impl Methods {
    /// No methods.
    pub fn empty() -> Self {
        Methods {
            names: [Method::Publickey; 3],
            len: 0,
        }
    }

    /// Whether `m` is listed.
    pub fn has(&self, m: Method) -> bool {
        let mut pos = 0;
        while pos < self.len {
            if pos < 3 && self.names[pos] == m {
                return true;
            }
            pos += 1;
        }
        false
    }

    /// Lists `m` after the others unless it is listed already.
    pub fn add(&mut self, m: Method) {
        if self.has(m) {
            return;
        }
        if self.len < 3 {
            self.names[self.len] = m;
            self.len += 1;
        }
    }
}

impl<B: Bytes, W: World<B>, A: Accounts<B>> Server<B, W, A> {
    /// RFC 4252 sections 4, 5.2 (`SshSpec.authComplete`).
    pub(crate) fn auth_complete(&self) -> bool {
        let plans = self.world.plans(&self.auth.account, &self.auth.service);
        let mut pos = 0;
        while pos < plans.len() {
            if plan_done(&plans[pos], &self.auth.completed) {
                return true;
            }
            pos += 1;
        }
        false
    }

    /// RFC 4252 section 5.1 (`SshSpec.methodNeeded`): some plan still
    /// requires another `m`.
    pub(crate) fn method_needed(&self, m: Method) -> bool {
        let plans = self.world.plans(&self.auth.account, &self.auth.service);
        let done = count(&self.auth.completed, m);
        let mut pos = 0;
        while pos < plans.len() {
            if count(&plans[pos], m) > done {
                return true;
            }
            pos += 1;
        }
        false
    }

    /// RFC 4252 sections 4, 5.1 (`SshSpec.canContinue`): the methods some
    /// plan still requires, each once, in plan order. A plan's `k`-th
    /// occurrence of a method remains when at least `k` + 1 more than were
    /// completed occur.
    pub(crate) fn can_continue(&self) -> Methods {
        let plans = self.world.plans(&self.auth.account, &self.auth.service);
        let done = [
            count(&self.auth.completed, Method::Publickey),
            count(&self.auth.completed, Method::Password),
            count(&self.auth.completed, Method::Hostbased),
        ];
        let mut out = Methods::empty();
        let mut pos = 0;
        while pos < plans.len() {
            let plan = &plans[pos];
            let mut seen = [0usize; 3];
            let mut i = 0;
            while i < plan.len() {
                let m = plan[i];
                let k = index(m);
                if seen[k] >= done[k] {
                    out.add(m);
                }
                seen[k] += 1;
                i += 1;
            }
            pos += 1;
        }
        out
    }

    /// RFC 4252 sections 5, 5.1 (`SshSpec.authReply`).
    pub(crate) fn auth_reply(&mut self, m: Msg<B, W::Num>, continuation: bool) {
        self.auth.busy = true;
        self.auth.continuation = continuation;
        self.hold(m);
    }

    /// RFC 4252 sections 5.1, 7-9 (`SshSpec.authResult`). `method` is the
    /// method that was tried; only a success records it.
    pub(crate) fn auth_result(&mut self, method: Option<Method>, ok: bool) {
        if ok {
            if let Some(m) = method {
                if self.method_needed(m) {
                    self.auth.completed.push(m);
                }
            }
        }
        if ok && self.auth_complete() {
            self.auth_reply(Msg::UserauthSuccess, false);
        } else {
            let methods = self.can_continue();
            self.auth_reply(
                Msg::UserauthFailureMethods {
                    methods,
                    partial_success: ok,
                },
                false,
            );
        }
    }

    /// RFC 4252 section 8 (`SshSpec.passwordProtected`): both directions
    /// are encrypted, and for a change also integrity protected.
    pub(crate) fn password_protected(&self, change: bool) -> bool {
        let Some(send) = &self.send_material else {
            return false;
        };
        let Some(receive) = &self.receive_material else {
            return false;
        };
        let out = self.world.negotiated(send);
        let inn = self.world.negotiated(receive);
        if names::is_none(out.enc_s2c.as_ref()) {
            return false;
        }
        if names::is_none(inn.enc_c2s.as_ref()) {
            return false;
        }
        if !change {
            return true;
        }
        if names::is_none(out.mac_s2c.as_ref()) {
            return false;
        }
        !names::is_none(inn.mac_c2s.as_ref())
    }

    fn session(&self) -> B {
        match &self.session_id {
            Some(sid) => sid.clone(),
            None => B::empty(),
        }
    }

    /// RFC 4252 sections 5, 7-9 (`SshSpec.authenticate`).
    #[inline(never)]
    pub(crate) fn authenticate(&mut self, request: AuthRequest<B>) {
        let AuthRequest {
            user,
            service,
            method,
        } = request;
        self.begin_request(&user, &service);
        if !self.world.service_available(&service) {
            self.auth_result(None, false);
            return;
        }
        if !self.accounts.known(&self.auth.account) {
            self.auth_result(None, false);
            return;
        }
        self.authenticate_method(user, service, method);
    }

    /// RFC 4252 section 5: a request for another user or service starts
    /// over with no methods completed; any request abandons a continuation.
    fn begin_request(&mut self, user: &B, service: &B) {
        let same_user = names::same(self.auth.user.as_ref(), user.as_ref());
        let same_service = names::same(self.auth.service.as_ref(), service.as_ref());
        if !(same_user && same_service) {
            self.auth.user = user.clone();
            self.auth.service = service.clone();
            self.auth.completed = Vec::new();
            self.auth.keys = Vec::new();
        }
        self.auth.account = self.world.normalize_user(user);
        self.auth.continuation = false;
    }

    /// RFC 4252 sections 5, 7-9: the method of a request for the known
    /// account, once the service is available.
    fn authenticate_method(&mut self, user: B, service: B, method: AuthMethod<B>) {
        match method {
            AuthMethod::None => {
                if self.auth_complete() {
                    self.auth_reply(Msg::UserauthSuccess, false);
                } else {
                    self.auth_result(None, false);
                }
            }
            AuthMethod::PublickeyQuery { alg, blob } => {
                if self.world.auth_algorithm(&alg)
                    && self
                        .accounts
                        .key_authorized(&self.auth.account, &alg, &blob)
                    && !self.key_used(&blob)
                {
                    self.auth_reply(Msg::UserauthPkOk { alg, blob }, true);
                } else {
                    self.auth_result(Some(Method::Publickey), false);
                }
            }
            AuthMethod::PublickeySigned { alg, key, sig } => {
                let ok =
                    !self.key_used(&key) && self.publickey_ok(user, service, alg, key.clone(), sig);
                self.key_result(Method::Publickey, key, ok);
            }
            AuthMethod::Password { password } => self.password(password),
            AuthMethod::PasswordChange { old, new } => self.password_change(old, new),
            AuthMethod::Hostbased {
                alg,
                key,
                host,
                client_user,
                sig,
            } => {
                let ok = !self.key_used(&key)
                    && self.hostbased_ok(user, service, alg, key.clone(), host, client_user, sig);
                self.key_result(Method::Hostbased, key, ok);
            }
            AuthMethod::Other { .. } => self.auth_result(None, false),
        }
    }

    /// Whether `key` completed a method of this login already.
    fn key_used(&self, key: &B) -> bool {
        let mut pos = 0;
        while pos < self.auth.keys.len() {
            if names::same(self.auth.keys[pos].as_ref(), key.as_ref()) {
                return true;
            }
            pos += 1;
        }
        false
    }

    /// `auth_result` of a method that `key` signs for.
    fn key_result(&mut self, method: Method, key: B, ok: bool) {
        if ok {
            self.auth.keys.push(key);
        }
        self.auth_result(Some(method), ok);
    }

    /// RFC 4252 section 7: the key is authorized and the signature over the
    /// session's request verifies.
    fn publickey_ok(&self, user: B, service: B, alg: B, key: B, sig: B) -> bool {
        if !self.world.auth_algorithm(&alg) {
            return false;
        }
        if !self.accounts.key_authorized(&self.auth.account, &alg, &key) {
            return false;
        }
        let signed = [
            Field::Str(self.session()),
            Field::Byte(50),
            Field::Str(user),
            Field::Str(service),
            Field::Name(Method::Publickey),
            Field::Byte(1),
            Field::Str(alg.clone()),
            Field::Str(key.clone()),
        ];
        self.world.verify(&alg, &key, &signed, &sig)
    }

    /// RFC 4252 section 9: the host key belongs to the named host, the host
    /// may log the user in, the address matches when it can be checked, and
    /// the signature verifies.
    fn hostbased_ok(
        &self,
        user: B,
        service: B,
        alg: B,
        key: B,
        host: B,
        client_user: B,
        sig: B,
    ) -> bool {
        if !self.world.hostbased_supported() {
            return false;
        }
        if !self.world.auth_algorithm(&alg) {
            return false;
        }
        if !self.world.host_key_belongs(&alg, &key, &host) {
            return false;
        }
        if !self
            .world
            .host_login_allowed(&self.auth.account, &host, &client_user)
        {
            return false;
        }
        if self.world.host_address_check_possible() {
            if !self.world.host_address_matches(&host) {
                return false;
            }
        }
        let signed = [
            Field::Str(self.session()),
            Field::Byte(50),
            Field::Str(user),
            Field::Str(service),
            Field::Name(Method::Hostbased),
            Field::Str(alg.clone()),
            Field::Str(key.clone()),
            Field::Str(host),
            Field::Str(client_user),
        ];
        self.world.verify(&alg, &key, &signed, &sig)
    }

    /// RFC 4252 section 8: a password request.
    fn password(&mut self, password: B) {
        let normalized = self.world.normalize_password(&password);
        if !self.password_protected(false)
            || !self.accounts.password_is(&self.auth.account, &normalized)
        {
            self.auth_result(Some(Method::Password), false);
        } else if self.accounts.expired(&self.auth.account) {
            let prompt = self.world.change_prompt();
            self.auth_reply(
                Msg::UserauthPasswdChangereq {
                    prompt,
                    lang: B::empty(),
                },
                true,
            );
        } else {
            self.auth_result(Some(Method::Password), true);
        }
    }

    /// RFC 4252 section 8: a password change request.
    fn password_change(&mut self, old: B, new: B) {
        let old = self.world.normalize_password(&old);
        if !self.world.password_change_supported()
            || !self.password_protected(true)
            || !self.accounts.password_is(&self.auth.account, &old)
        {
            self.auth_result(Some(Method::Password), false);
            return;
        }
        let new = self.world.normalize_password(&new);
        if !self.world.password_acceptable(&new) {
            let prompt = self.world.change_prompt();
            self.auth_reply(
                Msg::UserauthPasswdChangereq {
                    prompt,
                    lang: B::empty(),
                },
                true,
            );
        } else {
            self.accounts.set_password(&self.auth.account, new);
            self.auth_result(Some(Method::Password), true);
        }
    }

    /// RFC 4253 section 10: a SERVICE_REQUEST.
    #[inline(never)]
    fn service_request(&mut self, label: B, allowed: bool) {
        if !allowed || self.service.is_some() {
            self.disconnect(PROTOCOL_ERROR);
        } else if self.world.transport_service_permitted(&label) {
            let userauth = names::is_userauth(label.as_ref());
            self.service = Some(label.clone());
            self.hold(Msg::ServiceAccept {
                label: label.clone(),
            });

            if !userauth {
                let _ = self.notices.push(Notice::ServiceStarted { service: label });
            }
        } else {
            self.disconnect(SERVICE_NOT_AVAILABLE);
        }
    }

    /// Whether the transport service started is "ssh-userauth".
    fn userauth_started(&self) -> bool {
        match &self.service {
            Some(s) => names::is_userauth(s.as_ref()),
            None => false,
        }
    }

    /// RFC 4253 section 10: whether a message of a service arrives before
    /// any service but "ssh-userauth" is active.
    pub(crate) fn precedes_service(&self, number: u8) -> bool {
        number >= 80 && self.active_is_none()
    }

    /// RFC 4253 sections 10-11, RFC 4252 sections 5-6 (`SshSpec.process`):
    /// process the oldest received service packet.
    pub(crate) fn process(&mut self) {
        if !self.oldest_is_kept() {
            let Some(a) = self.take_arrival() else {
                return;
            };
            // Message number 50: the check for numbers from 80 on never
            // applies.
            if self.auth.accepted {
                return;
            }
            self.userauth_request(*a.request, a.service_allowed);
            return;
        }
        let Some(p) = self.inbox.pop() else {
            return;
        };
        self.kept_taken();
        let number = p.message.number();
        if self.precedes_service(number) {
            self.disconnect(PROTOCOL_ERROR);
            return;
        }
        if self.auth.accepted && number >= 50 && number <= 79 {
            return;
        }
        self.process_message(p, number);
    }

    /// RFC 4252 section 5 (`SshSpec.process`): a USERAUTH_REQUEST, which
    /// needs service traffic and the "ssh-userauth" service.
    fn userauth_request(&mut self, request: AuthRequest<B>, service_allowed: bool) {
        if !service_allowed || !self.userauth_started() {
            self.disconnect(PROTOCOL_ERROR);
        } else {
            self.authenticate(request);
        }
    }

    /// RFC 4253 section 11.4. A packet answered so is not processed while
    /// strict key exchange forbids the answer (`Server::answer_waits`).
    fn unimplemented(&mut self, sequence: u32) {
        let _ = self.transport_ready.push(Msg::Unimplemented { sequence });
    }

    fn process_message(&mut self, p: Inbound<B, W::Num>, number: u8) {
        let Inbound {
            message,
            payload,
            sequence,
            service_allowed,
            place,
        } = p;
        match message {
            Msg::Unrecognized { .. } => {
                if let Place::ExtInfo = place {
                    // RFC 8308 sections 2.2, 2.5: the client's EXT_INFO is
                    // taken. This server implements no extension, so every
                    // name in it is unrecognized and ignored with its value.
                } else if number >= 80 && !self.connection_active() {
                    let service = self.active_service();
                    let _ = self
                        .notices
                        .push(Notice::ServiceMessage { service, payload });
                } else {
                    self.unimplemented(sequence);
                }
            }
            Msg::ServiceRequest { label } => self.service_request(label, service_allowed),
            Msg::UserauthRequest(request) => self.userauth_request(*request, service_allowed),
            Msg::UserauthFailure { .. }
            | Msg::UserauthFailureMethods { .. }
            | Msg::UserauthSuccess
            | Msg::UserauthBanner { .. }
            | Msg::UserauthPkOk { .. }
            | Msg::UserauthPasswdChangereq { .. } => {
                self.unimplemented(sequence);
            }
            message => {
                if !service_allowed {
                    self.disconnect(PROTOCOL_ERROR);
                } else if self.connection_active() {
                    self.connection_message(message);
                } else if number >= 80 {
                    let service = self.active_service();
                    let _ = self
                        .notices
                        .push(Notice::ServiceMessage { service, payload });
                } else {
                    self.disconnect(PROTOCOL_ERROR);
                }
            }
        }
    }
}
