//! K0 simulator: exact models, pictures and texts. The browser only shows the
//! strings produced here and sends back the actions of the viewer.

pub mod app;
pub mod completion;
mod draw;
pub mod forwarding;
pub mod semisimple;
pub mod text;

/// Plain C interface for the page, without a binding generator. Strings cross
/// as UTF-8 in one shared buffer.
#[cfg(target_arch = "wasm32")]
mod page {
    use crate::app::App;
    use std::cell::RefCell;

    thread_local! {
        static APP: RefCell<App> = RefCell::new(App::default());
        static BUFFER: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    }

    fn give(text: String) -> usize {
        BUFFER.with_borrow_mut(|b| {
            *b = text.into_bytes();
            b.len()
        })
    }

    /// Makes room for `len` bytes and returns where to write them.
    #[unsafe(no_mangle)]
    extern "C" fn reserve(len: usize) -> *mut u8 {
        BUFFER.with_borrow_mut(|b| {
            *b = vec![0; len];
            b.as_mut_ptr()
        })
    }

    #[unsafe(no_mangle)]
    extern "C" fn buffer() -> *const u8 {
        BUFFER.with_borrow(|b| b.as_ptr())
    }

    /// Applies the action written in the buffer.
    #[unsafe(no_mangle)]
    extern "C" fn act() {
        let action = BUFFER.with_borrow(|b| String::from_utf8_lossy(b).into_owned());
        APP.with_borrow_mut(|a| a.act(&action));
    }

    #[unsafe(no_mangle)]
    extern "C" fn tick(ms: f64) -> bool {
        APP.with_borrow_mut(|a| a.tick(ms))
    }

    #[unsafe(no_mangle)]
    extern "C" fn stage(w: f64, h: f64) -> usize {
        give(APP.with_borrow(|a| a.stage(w, h)))
    }

    #[unsafe(no_mangle)]
    extern "C" fn panel() -> usize {
        give(APP.with_borrow(crate::text::panel))
    }
}
