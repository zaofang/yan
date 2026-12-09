//! File types for source discovery. Walk only real directories and include only regular files.

use std::fs::FileType;
use std::io;
use std::path::Path;

pub fn kind(path: &Path) -> io::Result<FileType> {
    std::fs::symlink_metadata(path).map(|meta| meta.file_type())
}
